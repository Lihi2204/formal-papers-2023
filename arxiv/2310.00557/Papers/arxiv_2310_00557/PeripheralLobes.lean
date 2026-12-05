module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Guilherme Zeus Dantas e Moura,
   Runtian Zhou, "Outerplanar Tur\'an number of a cycle", arXiv:2310.00557,
   https://arxiv.org/abs/2310.00557v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2310_00557.Defs
public import Papers.arxiv_2310_00557.InnerFacesEuler
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Basic
import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
import Papers.arxiv_2310_00557.FaceBoundary
import Papers.arxiv_2310_00557.InnerFaceCycle
import Papers.arxiv_2310_00557.OuterplanarEquiv

/-!
# Peripheral Lobe Decomposition Around an Innerface and Acyclicity of the Weak Dual

This module constructs the peripheral lobe decomposition of a finite outerplanar plane graph
around any innerface `f` (`innerFaceCycleVert`, `innerFaceLobe`,
`innerFace_peripheral_decomposition`), proves cycle localization, innerface isolation, and
biconnectivity preservation on peripheral lobes, and defines the weak dual graph (`weakDual`) and
proves its acyclicity (`isAcyclic_weakDual`) in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_00557.cycNext`, `Papers.arxiv_2310_00557.three_le_faceSize`
- `Papers.arxiv_2310_00557.innerFaceCycleVert`, `Papers.arxiv_2310_00557.innerFaceLobe`,
  `Papers.arxiv_2310_00557.innerFaceLobe_spec`,
  `Papers.arxiv_2310_00557.innerFace_peripheral_decomposition`
- `Papers.arxiv_2310_00557.range_subset_or_existsUnique_innerFaceLobe_of_isCycle`,
  `Papers.arxiv_2310_00557.existsUnique_innerFaceLobe_of_innerFace_ne`
- `Papers.arxiv_2310_00557.connected_and_not_isCutVertex_induce_innerFaceLobe`,
  `Papers.arxiv_2310_00557.isVertexConnected_two_induce_innerFaceLobe`
- `Papers.arxiv_2310_00557.weakDual`, `Papers.arxiv_2310_00557.isAcyclic_weakDual`

## Source correspondence

- `outerplanarck.tex`, lines 117–125 and 203–224 (Figure 1).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2310_00557

open Complex Function Set SimpleGraph Topology

/-! ### 1. Cyclic index arithmetic on `Fin ℓ` -/

section CyclicIndex

/-- Cyclic successor `i ↦ (i + 1) mod ℓ` on `Fin ℓ`. -/
@[expose]
def cycNext {ℓ : ℕ} (i : Fin ℓ) : Fin ℓ :=
  ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩

/-- Explicit unfolding of `cycNext`. -/
theorem cycNext_def {ℓ : ℕ} (i : Fin ℓ) :
    cycNext i =
      ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩ := rfl

/-- Value of `cycNext i` in `ℕ`. -/
@[simp, grind =]
theorem val_cycNext {ℓ : ℕ} (i : Fin ℓ) : (cycNext i).val = (i.val + 1) % ℓ := rfl

private lemma mod_add_eq_of_lt {ℓ x d : ℕ} (hx : x < ℓ) (hd : d < ℓ) :
    (x + d) % ℓ = if x + d < ℓ then x + d else x + d - ℓ := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private def cycShift {ℓ : ℕ} (a : Fin ℓ) (d : ℕ) : Fin ℓ :=
  ⟨(a.val + d) % ℓ, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt)⟩

private lemma cycShift_zero {ℓ : ℕ} (a : Fin ℓ) : cycShift a 0 = a := by
  ext; simp [cycShift, Nat.mod_eq_of_lt a.isLt]

private lemma cycShift_self {ℓ : ℕ} (a : Fin ℓ) : cycShift a ℓ = a := by
  ext; simp [cycShift, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

private lemma cycNext_cycShift {ℓ : ℕ} (a : Fin ℓ) (d : ℕ) :
    cycNext (cycShift a d) = cycShift a (d + 1) := by
  ext; simp only [cycShift, val_cycNext]; rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma cycShift_injOn {ℓ : ℕ} (a : Fin ℓ) {d₁ d₂ : ℕ} (hd₁ : d₁ < ℓ) (hd₂ : d₂ < ℓ)
    (h : cycShift a d₁ = cycShift a d₂) : d₁ = d₂ := by
  have hv := congrArg Fin.val h; simp only [cycShift] at hv
  rw [mod_add_eq_of_lt a.isLt hd₁, mod_add_eq_of_lt a.isLt hd₂] at hv
  have := a.isLt; split_ifs at hv <;> omega

private lemma exists_cycShift_eq {ℓ : ℕ} (a b : Fin ℓ) : ∃ d < ℓ, cycShift a d = b := by
  have ha := a.isLt; have hb := b.isLt
  refine ⟨(b.val + ℓ - a.val) % ℓ, Nat.mod_lt _ (by omega), ?_⟩; ext; simp only [cycShift]
  rw [Nat.add_mod_mod, show a.val + (b.val + ℓ - a.val) = b.val + ℓ by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hb]

/-- `cycNext` is injective on `Fin ℓ`. -/
theorem cycNext_injective {ℓ : ℕ} : Injective (cycNext (ℓ := ℓ)) := fun i j h ↦ by
  have hi := i.isLt; have hj := j.isLt
  have hv := congrArg Fin.val h; simp only [val_cycNext] at hv
  by_cases h1 : 1 < ℓ
  · rw [mod_add_eq_of_lt hi h1, mod_add_eq_of_lt hj h1] at hv; ext; split_ifs at hv <;> omega
  · ext; omega

/-- For `2 ≤ ℓ`, `cycNext i` is distinct from `i`. -/
theorem cycNext_ne_self {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (i : Fin ℓ) : cycNext i ≠ i := fun h ↦ by
  have := cycShift_injOn i (d₁ := 1) (d₂ := 0) (by omega) (by omega)
    (h.trans (cycShift_zero i).symm); omega

/-- For `3 ≤ ℓ`, `cycNext (cycNext i)` is distinct from `i`. -/
theorem cycNext_cycNext_ne_self {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (i : Fin ℓ) :
    cycNext (cycNext i) ≠ i := fun h ↦ by
  have h2 : cycShift i 2 = cycShift i 0 := by
    simpa only [← cycNext_cycShift, cycShift_zero] using h
  have := cycShift_injOn i (by omega) (by omega) h2; omega

end CyclicIndex

/-! ### 2. Peripheral lobe decomposition around an innerface -/

section PeripheralLobes

variable {V : Type*}

private lemma connected_of_forall_reachable {G : SimpleGraph V} {S : Set V} {x₀ : V}
    (hx₀ : x₀ ∈ S) (h : ∀ y : S, (G.induce S).Reachable ⟨x₀, hx₀⟩ y) :
    (G.induce S).Connected :=
  let _ : Nonempty S := ⟨⟨x₀, hx₀⟩⟩; ⟨fun u w ↦ (h u).symm.trans (h w)⟩

private lemma sum_ncard_of_pairwise_disjoint {α : Type*} [Finite α] {ℓ : ℕ} {S : Fin ℓ → Set α}
    (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j)) :
    (∑ i : Fin ℓ, (S i).ncard) = (⋃ i : Fin ℓ, S i).ncard := by
  classical
  let fS : Fin ℓ → Finset α := fun i ↦ (toFinite (S i)).toFinset
  have hdisjF : (↑(Finset.univ : Finset (Fin ℓ)) : Set (Fin ℓ)).PairwiseDisjoint fS :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun x hxi hxj ↦
      Set.disjoint_left.mp (hdisj hij) ((toFinite _).mem_toFinset.mp hxi)
        ((toFinite _).mem_toFinset.mp hxj)
  have hunion : ((Finset.univ.biUnion fS : Finset α) : Set α) = ⋃ i : Fin ℓ, S i := by
    ext x; simp [fS]
  rw [← hunion, ncard_coe_finset, Finset.card_biUnion hdisjF]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← ncard_coe_finset, Finite.coe_toFinset]

private def cycRange {ℓ : ℕ} (v : Fin ℓ → V) (a : Fin ℓ) (s t : ℕ) : Set V :=
  {x : V | ∃ d, s ≤ d ∧ d ≤ t ∧ x = v (cycShift a d)}

private lemma connected_cycRange {ℓ : ℕ} {G : SimpleGraph V} {v : Fin ℓ → V}
    (hadj : ∀ i : Fin ℓ, G.Adj (v i) (v (cycNext i))) (a : Fin ℓ) {s t : ℕ} (hst : s ≤ t) :
    (G.induce (cycRange v a s t)).Connected := by
  let S := cycRange v a s t
  have hs_mem : v (cycShift a s) ∈ S := ⟨s, le_rfl, hst, rfl⟩
  refine connected_of_forall_reachable hs_mem fun ⟨_, d, hsd, hdt, rfl⟩ ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hsd
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : (G.induce S).Adj ⟨v (cycShift a (s + k)), ⟨s + k, by omega, by omega, rfl⟩⟩
        ⟨v (cycShift a (s + (k + 1))), ⟨s + (k + 1), by omega, hdt, rfl⟩⟩ := by
      change G.Adj (v (cycShift a (s + k))) (v (cycShift a (s + (k + 1))))
      rw [show s + (k + 1) = (s + k) + 1 by omega, ← cycNext_cycShift]; exact hadj _
    exact (ih (Nat.le_add_right s k) (by omega)).trans hstep.reachable

private lemma disjoint_cycRange {ℓ : ℕ} {v : Fin ℓ → V} (hv : Injective v) (a : Fin ℓ)
    {s₁ t₁ s₂ t₂ : ℕ} (ht₁ : t₁ < ℓ) (ht₂ : t₂ < ℓ)
    (hne : ∀ d, s₁ ≤ d → d ≤ t₁ → s₂ ≤ d → d ≤ t₂ → False) :
    Disjoint (cycRange v a s₁ t₁) (cycRange v a s₂ t₂) :=
  Set.disjoint_left.mpr fun _ ⟨d₁, h1, h2, hEq₁⟩ ⟨d₂, h3, h4, hEq₂⟩ ↦ by
    have hd := cycShift_injOn a (by omega) (by omega) (hv (hEq₁.symm.trans hEq₂))
    exact hne d₁ h1 h2 (hd ▸ h3) (hd ▸ h4)

private lemma not_nonconsecutive_neighbors_of_connected_compl {ℓ : ℕ} {G : SimpleGraph V}
    (hG : G.IsOuterplanar) (hℓ : 3 ≤ ℓ) {v : Fin ℓ → V} (hv : Injective v)
    (hadj : ∀ i : Fin ℓ, G.Adj (v i) (v (cycNext i)))
    {K : Set V} (hK_sub : K ⊆ (Set.range v)ᶜ) (hK_conn : (G.induce K).Connected)
    {a b : Fin ℓ} (ha : ∃ u ∈ K, G.Adj u (v a)) (hb : ∃ u ∈ K, G.Adj u (v b)) :
    a = b ∨ b = cycNext a ∨ a = cycNext b := by
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hab, hb_next, ha_next⟩
  obtain ⟨r, hr_lt, hr_eq⟩ := exists_cycShift_eq a b
  have hr2 : 2 ≤ r := by
    by_contra hlt2; interval_cases r
    · rw [cycShift_zero] at hr_eq; exact hab hr_eq
    · exact hb_next hr_eq.symm
  have hr_ub : r + 2 ≤ ℓ := by
    by_contra hgt; exact ha_next
      (by rw [← hr_eq, cycNext_cycShift, show r + 1 = ℓ by omega, cycShift_self])
  let M : Fin 2 ⊕ Fin 3 → Set V
    | .inl 0 => cycRange v a 0 0 | .inl 1 => cycRange v a r r
    | .inr 0 => cycRange v a 1 (r - 1) | .inr 1 => cycRange v a (r + 1) (ℓ - 1) | .inr 2 => K
  have hva : v a ∈ cycRange v a 0 0 := ⟨0, le_rfl, le_rfl, congrArg v (cycShift_zero a).symm⟩
  have hvb : v b ∈ cycRange v a r r := ⟨r, le_rfl, le_rfl, congrArg v hr_eq.symm⟩
  have hdisj_K : ∀ s t, Disjoint (cycRange v a s t) K := fun s t ↦
    Set.disjoint_left.mpr fun _ ⟨d, _, _, hEq⟩ hxK ↦ hK_sub hxK ⟨cycShift a d, hEq.symm⟩
  have hmodel : IsMinorModel (completeBipartiteGraph (Fin 2) (Fin 3)) G M := by
    rw [isMinorModel_iff]; refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (p | q)
      · fin_cases p <;> [exact ⟨v a, hva⟩; exact ⟨v b, hvb⟩]
      · fin_cases q
        · exact ⟨v (cycShift a 1), 1, le_rfl, by omega, rfl⟩
        · exact ⟨v (cycShift a (r + 1)), r + 1, le_rfl, by omega, rfl⟩
        · obtain ⟨⟨x, hx⟩⟩ := hK_conn.nonempty; exact ⟨x, hx⟩
    · rintro (p | q)
      · fin_cases p <;> exact connected_cycRange hadj a le_rfl
      · fin_cases q <;> (first | exact connected_cycRange hadj a (by omega) | exact hK_conn)
    · intro u w huw; rcases u with p | q <;> rcases w with p' | q'
      · fin_cases p <;> fin_cases p' <;>
          first
          | exact (huw rfl).elim
          | exact disjoint_cycRange hv a (by omega) (by omega) (by intros; omega)
      · fin_cases p <;> fin_cases q' <;>
          first
          | exact hdisj_K _ _
          | exact disjoint_cycRange hv a (by omega) (by omega) (by intros; omega)
      · fin_cases p' <;> fin_cases q <;>
          first
          | exact (hdisj_K _ _).symm
          | exact disjoint_cycRange hv a (by omega) (by omega) (by intros; omega)
      · fin_cases q <;> fin_cases q' <;>
          first
          | exact (huw rfl).elim | exact hdisj_K _ _ | exact (hdisj_K _ _).symm
          | exact disjoint_cycRange hv a (by omega) (by omega) (by intros; omega)
    · have hadj_pair : ∀ (p : Fin 2) (q : Fin 3),
          ∃ x ∈ M (.inl p), ∃ y ∈ M (.inr q), G.Adj x y := fun p q ↦ by
        fin_cases p <;> fin_cases q
        · exact ⟨v a, hva, v (cycShift a 1), ⟨1, le_rfl, by omega, rfl⟩, hadj a⟩
        · have hstep := hadj (cycShift a (ℓ - 1))
          rw [cycNext_cycShift, show ℓ - 1 + 1 = ℓ by omega, cycShift_self] at hstep
          exact ⟨v a, hva, v (cycShift a (ℓ - 1)), ⟨ℓ - 1, by omega, le_rfl, rfl⟩, hstep.symm⟩
        · obtain ⟨u, hu, huadj⟩ := ha; exact ⟨v a, hva, u, hu, huadj.symm⟩
        · have hstep := hadj (cycShift a (r - 1))
          rw [cycNext_cycShift, show r - 1 + 1 = r by omega, hr_eq] at hstep
          exact ⟨v b, hvb, v (cycShift a (r - 1)), ⟨r - 1, by omega, le_rfl, rfl⟩, hstep.symm⟩
        · have hstep := hadj (cycShift a r); rw [cycNext_cycShift, hr_eq] at hstep
          exact ⟨v b, hvb, v (cycShift a (r + 1)), ⟨r + 1, le_rfl, by omega, rfl⟩, hstep⟩
        · obtain ⟨u, hu, huadj⟩ := hb; exact ⟨v b, hvb, u, hu, huadj.symm⟩
      rintro (p | q) (p' | q') h
      · simp [completeBipartiteGraph] at h
      · exact hadj_pair p q'
      · obtain ⟨x, hx, y, hy, hxy⟩ := hadj_pair p' q; exact ⟨y, hy, x, hx, hxy.symm⟩
      · simp [completeBipartiteGraph] at h
  exact hG.not_isMinor_completeBipartiteGraph_fin2_fin3
    ((SimpleGraph.isMinor_iff _ _).mpr ⟨M, hmodel⟩)

private lemma not_three_neighbors_of_connected_compl {ℓ : ℕ} {G : SimpleGraph V}
    (hG : G.IsOuterplanar) (hℓ3 : ℓ = 3) {v : Fin ℓ → V} (hv : Injective v)
    (hadj : ∀ i : Fin ℓ, G.Adj (v i) (v (cycNext i)))
    {K : Set V} (hK_sub : K ⊆ (Set.range v)ᶜ) (hK_conn : (G.induce K).Connected) :
    ¬ ∀ a : Fin ℓ, ∃ u ∈ K, G.Adj u (v a) := by
  subst hℓ3; intro hall
  let M : Fin 4 → Set V | 0 => {v 0} | 1 => {v 1} | 2 => {v 2} | 3 => K
  have hsing : ∀ x : V, (G.induce ({x} : Set V)).Connected := fun x ↦
    connected_of_forall_reachable (x₀ := x) rfl fun ⟨y, hy⟩ ↦ by subst hy; rfl
  have hdisj_K : ∀ a : Fin 3, Disjoint ({v a} : Set V) K := fun a ↦
    disjoint_singleton_left.mpr fun hxK ↦ hK_sub hxK (mem_range_self a)
  have hmodel : IsMinorModel (completeGraph (Fin 4)) G M := by
    rw [isMinorModel_iff]; refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;>
        first
        | exact ⟨_, rfl⟩ | (obtain ⟨⟨x, hx⟩⟩ := hK_conn.nonempty; exact ⟨x, hx⟩)
    · intro i; fin_cases i <;> (first | exact hsing _ | exact hK_conn)
    · intro i j hij; fin_cases i <;> fin_cases j <;>
        first
        | exact (hij rfl).elim | exact hdisj_K _ | exact (hdisj_K _).symm
        | (simp only [M, disjoint_singleton]; exact hv.ne (by decide))
    · intro i j hij; fin_cases i <;> fin_cases j <;>
        first
        | exact (hij rfl).elim
        | exact ⟨_, rfl, _, rfl, hadj 0⟩ | exact ⟨_, rfl, _, rfl, (hadj 0).symm⟩
        | exact ⟨_, rfl, _, rfl, hadj 1⟩ | exact ⟨_, rfl, _, rfl, (hadj 1).symm⟩
        | exact ⟨_, rfl, _, rfl, hadj 2⟩ | exact ⟨_, rfl, _, rfl, (hadj 2).symm⟩
        | (obtain ⟨u, hu, h⟩ := hall 0; exact ⟨_, rfl, u, hu, h.symm⟩)
        | (obtain ⟨u, hu, h⟩ := hall 1; exact ⟨_, rfl, u, hu, h.symm⟩)
        | (obtain ⟨u, hu, h⟩ := hall 2; exact ⟨_, rfl, u, hu, h.symm⟩)
        | (obtain ⟨u, hu, h⟩ := hall 0; exact ⟨u, hu, _, rfl, h⟩)
        | (obtain ⟨u, hu, h⟩ := hall 1; exact ⟨u, hu, _, rfl, h⟩)
        | (obtain ⟨u, hu, h⟩ := hall 2; exact ⟨u, hu, _, rfl, h⟩)
  exact hG.not_isMinor_completeGraph_fin4 ((SimpleGraph.isMinor_iff _ _).mpr ⟨M, hmodel⟩)

private lemma exists_lobe_index_of_connected_compl {ℓ : ℕ} {G : SimpleGraph V}
    (hG : G.IsOuterplanar) (hℓ : 3 ≤ ℓ) {v : Fin ℓ → V} (hv : Injective v)
    (hadj : ∀ i : Fin ℓ, G.Adj (v i) (v (cycNext i)))
    {K : Set V} (hK_sub : K ⊆ (Set.range v)ᶜ) (hK_conn : (G.induce K).Connected) :
    ∃ i : Fin ℓ, ∀ a : Fin ℓ, (∃ u ∈ K, G.Adj u (v a)) → a = i ∨ a = cycNext i := by
  classical
  let N : Set (Fin ℓ) := {a : Fin ℓ | ∃ u ∈ K, G.Adj u (v a)}
  by_cases hN : N.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hN
    by_cases hprev : ∃ b ∈ N, b ≠ a₀ ∧ a₀ = cycNext b
    · obtain ⟨b, hb, _, rfl⟩ := hprev; refine ⟨b, fun a ha ↦ ?_⟩
      by_contra hnot; push Not at hnot; rcases hnot with ⟨hab, ha_nb⟩
      have ha_eq : a = cycNext (cycNext b) :=
        (not_nonconsecutive_neighbors_of_connected_compl hG hℓ hv hadj hK_sub hK_conn ha₀ ha).elim
          (fun h ↦ (ha_nb h.symm).elim) fun h ↦
          h.elim id fun h' ↦ (hab (cycNext_injective h').symm).elim
      have hb_eq : b = cycNext a :=
        (not_nonconsecutive_neighbors_of_connected_compl hG hℓ hv hadj hK_sub hK_conn hb ha).elim
          (fun h ↦ (hab h.symm).elim) fun h ↦ h.elim (fun h' ↦ (ha_nb h').elim) id
      have h3 : cycNext (cycNext (cycNext b)) = b := by rw [← ha_eq, ← hb_eq]
      have h3' : cycShift b 3 = cycShift b 0 := by
        simpa only [← cycNext_cycShift, cycShift_zero] using h3
      have hℓ_eq3 : ℓ = 3 := by
        by_contra hne3; have := cycShift_injOn b (by omega) (by omega) h3'; omega
      refine not_three_neighbors_of_connected_compl hG hℓ_eq3 hv hadj hK_sub hK_conn fun x ↦ ?_
      have hx_cases : x = b ∨ x = cycNext b ∨ x = a := by
        subst hℓ_eq3; rw [ha_eq]; fin_cases b <;> fin_cases x <;> decide
      rcases hx_cases with rfl | rfl | rfl <;> assumption
    · push Not at hprev; refine ⟨a₀, fun a ha ↦ ?_⟩
      rcases not_nonconsecutive_neighbors_of_connected_compl hG hℓ hv hadj hK_sub hK_conn
        ha₀ ha with rfl | rfl | hEq
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact if ha_eq : a = a₀ then Or.inl ha_eq else (hprev a ha ha_eq hEq).elim
  · rw [not_nonempty_iff_eq_empty] at hN
    exact ⟨⟨0, by omega⟩, fun a ha ↦ False.elim (by change a ∈ N at ha; simp [hN] at ha)⟩

private lemma connected_componentSet_compl {G : SimpleGraph V} {S : Set V}
    (K : (G.induce Sᶜ).ConnectedComponent) :
    (G.induce {w : V |
      ∃ hw : w ∉ S, (G.induce Sᶜ).connectedComponentMk ⟨w, hw⟩ = K}).Connected := by
  let M : Set V := {w : V | ∃ hw : w ∉ S, (G.induce Sᶜ).connectedComponentMk ⟨w, hw⟩ = K}
  obtain ⟨⟨w₀, hw₀⟩, rfl⟩ := K.exists_rep
  have hwalk : ∀ {a b : ↥Sᶜ} (p : (G.induce Sᶜ).Walk a b) (ha : a.1 ∈ M) (hb : b.1 ∈ M),
      (G.induce M).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
    intro a b p ha hb; induction p with
    | nil => rfl
    | @cons u₁ u₂ _ hadj _ ih =>
      have hu₂ : u₂.1 ∈ M := ⟨u₂.2, (ConnectedComponent.eq.mpr hadj.symm.reachable).trans ha.2⟩
      have hadjM : (G.induce M).Adj ⟨u₁.1, ha⟩ ⟨u₂.1, hu₂⟩ := hadj
      exact hadjM.reachable.trans (ih hu₂ hb)
  refine connected_of_forall_reachable ⟨hw₀, rfl⟩ fun ⟨w, hw, hK⟩ ↦ ?_
  obtain ⟨p⟩ := ConnectedComponent.eq.mp hK.symm; exact hwalk p ⟨hw₀, rfl⟩ ⟨hw, hK⟩

section OuterplanarLobes

variable [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
  {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}

private noncomputable def innerFaceCycleChoice (hO : IsOuterplanarDrawing G ν γ)
    (f : InnerFace G ν γ) : List V :=
  (exists_bounding_cycle_of_innerFace hO f).choose_spec.choose_spec.choose

private lemma innerFaceCycleChoice_spec (hO : IsOuterplanarDrawing G ν γ) (f : InnerFace G ν γ) :
    ∃ (v₀ : V) (c : G.Walk v₀ v₀),
      let C := innerFaceCycleChoice hO f
      c.IsCycle ∧ ChenYuPlanar.IsSimpleCycle G C ∧ C = c.support.dropLast ∧
      faceSize f = c.length ∧ 3 ≤ faceSize f ∧ innerFaceEdges f = {e | e ∈ c.edges} ∧
      (∀ ⦃x y : V⦄, x ∈ c.support → y ∈ c.support → G.Adj x y → s(x, y) ∈ c.edges) ∧
      innerFaceSet f = TauCeti.jordanInside (ChenYuPlanar.cycleCurve ν γ C) ∧
      frontier (innerFaceSet f) = ChenYuPlanar.cycleCurve ν γ C :=
  ⟨_, _, (exists_bounding_cycle_of_innerFace hO f).choose_spec.choose_spec.choose_spec⟩

/-- Every innerface of a finite outerplanar plane drawing has size at least `3`. -/
theorem three_le_faceSize (hO : IsOuterplanarDrawing G ν γ) (f : InnerFace G ν γ) :
    3 ≤ faceSize f :=
  (innerFaceCycleChoice_spec hO f).choose_spec.choose_spec.2.2.2.2.1

private lemma length_innerFaceCycleChoice (hO : IsOuterplanarDrawing G ν γ)
    (f : InnerFace G ν γ) : (innerFaceCycleChoice hO f).length = faceSize f := by
  obtain ⟨_, c, hc, _, hC_eq, hlen, _⟩ := innerFaceCycleChoice_spec hO f
  rw [hC_eq, (walk_cycle_to_simpleCycle_list hc).2.1, hlen]

/-- Cyclic enumeration `v : Fin (faceSize f) → V` of the boundary vertices of an innerface `f` in
a finite outerplanar plane drawing. -/
noncomputable def innerFaceCycleVert (hO : IsOuterplanarDrawing G ν γ) (f : InnerFace G ν γ)
    (i : Fin (faceSize f)) : V :=
  (innerFaceCycleChoice hO f)[i.val]'(by rw [length_innerFaceCycleChoice hO f]; exact i.isLt)

private lemma innerFaceCycleVert_props (hO : IsOuterplanarDrawing G ν γ) (f : InnerFace G ν γ) :
    let v := innerFaceCycleVert hO f
    Injective v ∧ (∀ i : Fin (faceSize f), G.Adj (v i) (v (cycNext i))) ∧
      Set.range v = {x | x ∈ innerFaceCycleChoice hO f} ∧
      innerFaceEdges f = Set.range (fun i : Fin (faceSize f) ↦ s(v i, v (cycNext i))) ∧
      Injective (fun i : Fin (faceSize f) ↦ s(v i, v (cycNext i))) ∧
      (∀ a b : Fin (faceSize f), G.Adj (v a) (v b) → s(v a, v b) ∈ innerFaceEdges f) := by
  obtain ⟨_, c, hc, hC_simp, hC_eq, _, hℓ3, hedges, hinduced, _⟩ := innerFaceCycleChoice_spec hO f
  have hlen := length_innerFaceCycleChoice hO f
  let v := innerFaceCycleVert hO f
  have hv_inj : Injective v := fun i j hij ↦ Fin.ext <| Fin.mk.inj <|
    (List.nodup_iff_injective_getElem.mp hC_simp.1 :
      Injective fun k : Fin (innerFaceCycleChoice hO f).length ↦ (innerFaceCycleChoice hO f)[k.1])
      (a₁ := ⟨i.val, by rw [hlen]; exact i.isLt⟩) (a₂ := ⟨j.val, by rw [hlen]; exact j.isLt⟩) hij
  have hv_adj : ∀ i : Fin (faceSize f), G.Adj (v i) (v (cycNext i)) := fun i ↦ by
    have hadj := hC_simp.2.2 i.val (by rw [hlen]; exact i.isLt)
    dsimp only [v, innerFaceCycleVert]; convert hadj using 2; simp [hlen]
  have hv_range : Set.range v = {x | x ∈ innerFaceCycleChoice hO f} := by
    ext x; simp only [mem_range, mem_ofPred_eq, List.mem_iff_getElem, v, innerFaceCycleVert]
    exact ⟨fun ⟨i, h⟩ ↦ ⟨i.val, by rw [hlen]; exact i.isLt, h⟩,
      fun ⟨n, hn, h⟩ ↦ ⟨⟨n, by rw [← hlen]; exact hn⟩, h⟩⟩
  have hv_edges : innerFaceEdges f = Set.range (fun i ↦ s(v i, v (cycNext i))) := by
    have hce := (walk_cycle_to_simpleCycle_list hc).2.2.2
    rw [← hC_eq] at hce; rw [hedges, ← hce]; ext e
    change (∃ (n : ℕ) (hn : n < (innerFaceCycleChoice hO f).length),
      e = s((innerFaceCycleChoice hO f)[n],
        (innerFaceCycleChoice hO f)[(n + 1) % (innerFaceCycleChoice hO f).length]'(
          Nat.mod_lt _ (by omega)))) ↔ e ∈ Set.range (fun i ↦ s(v i, v (cycNext i)))
    simp only [mem_range, v, innerFaceCycleVert]
    exact ⟨fun ⟨n, hn, h⟩ ↦
        ⟨⟨n, by rw [← hlen]; exact hn⟩, by convert h.symm using 2; simp [hlen]⟩,
      fun ⟨i, h⟩ ↦ ⟨i.val, by rw [hlen]; exact i.isLt, by convert h.symm using 2; simp [hlen]⟩⟩
  have he_inj : Injective (fun i ↦ s(v i, v (cycNext i))) := fun i j hij ↦ by
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hv_inj h1
    · exact (cycNext_cycNext_ne_self hℓ3 j (by rw [← hv_inj h1, hv_inj h2])).elim
  have hv_ind : ∀ a b : Fin (faceSize f), G.Adj (v a) (v b) → s(v a, v b) ∈ innerFaceEdges f := by
    intro a b hadj; have hmem := (walk_cycle_to_simpleCycle_list hc).2.2.1
    rw [← hC_eq] at hmem; rw [hedges]
    exact hinduced ((hmem _).mp (hv_range.subset (mem_range_self a)))
      ((hmem _).mp (hv_range.subset (mem_range_self b))) hadj
  exact ⟨hv_inj, hv_adj, hv_range, hv_edges, he_inj, hv_ind⟩

private lemma exists_compLobeIdx (hO : IsOuterplanarDrawing G ν γ) (f : InnerFace G ν γ)
    (K : (G.induce (Set.range (innerFaceCycleVert hO f))ᶜ).ConnectedComponent) :
    ∃ i : Fin (faceSize f), ∀ a : Fin (faceSize f),
      (∃ u ∈ {w : V | ∃ hw : w ∉ Set.range (innerFaceCycleVert hO f),
        (G.induce (Set.range (innerFaceCycleVert hO f))ᶜ).connectedComponentMk ⟨w, hw⟩ = K},
        G.Adj u (innerFaceCycleVert hO f a)) → a = i ∨ a = cycNext i :=
  have hp := innerFaceCycleVert_props hO f
  exists_lobe_index_of_connected_compl hO.isOuterplanar (three_le_faceSize hO f) hp.1 hp.2.1
    (fun _ ⟨hw, _⟩ ↦ hw) (connected_componentSet_compl K)

private noncomputable def compLobeIdx (hO : IsOuterplanarDrawing G ν γ) (f : InnerFace G ν γ)
    (K : (G.induce (Set.range (innerFaceCycleVert hO f))ᶜ).ConnectedComponent) :
    Fin (faceSize f) :=
  (exists_compLobeIdx hO f K).choose

/-- Peripheral vertex lobes `L : Fin (faceSize f) → Set V` around an innerface `f` in a finite
outerplanar plane drawing, assigning each boundary edge `s(v i, v (cycNext i))` together with its
attached exterior connected components to lobe `i`. -/
noncomputable def innerFaceLobe (hO : IsOuterplanarDrawing G ν γ) (f : InnerFace G ν γ)
    (i : Fin (faceSize f)) : Set V :=
  let v := innerFaceCycleVert hO f
  {v i, v (cycNext i)} ∪ {w : V | ∃ hw : w ∉ Set.range v,
    compLobeIdx hO f ((G.induce (Set.range v)ᶜ).connectedComponentMk ⟨w, hw⟩) = i}

/-- Full vertex-coverage, intersection, cardinality, and edge-partition specification of
`(innerFaceCycleVert hO f, innerFaceLobe hO f)`. -/
theorem innerFaceLobe_spec (hO : IsOuterplanarDrawing G ν γ) (f : InnerFace G ν γ) :
    let ℓ := faceSize f; let v := innerFaceCycleVert hO f; let L := innerFaceLobe hO f
    Injective v ∧ (∀ i : Fin ℓ, G.Adj (v i) (v (cycNext i))) ∧
    innerFaceEdges f = Set.range (fun i : Fin ℓ ↦ s(v i, v (cycNext i))) ∧
    Injective (fun i : Fin ℓ ↦ s(v i, v (cycNext i))) ∧
    (∀ a b : Fin ℓ, G.Adj (v a) (v b) → s(v a, v b) ∈ innerFaceEdges f) ∧
    (∀ i : Fin ℓ, v i ∈ L i ∧ v (cycNext i) ∈ L i) ∧
    (∀ i : Fin ℓ, L i ∩ Set.range v = {v i, v (cycNext i)}) ∧
    (⋃ i : Fin ℓ, L i) = Set.univ ∧
    (∀ i : Fin ℓ, L i ∩ L (cycNext i) = {v (cycNext i)}) ∧
    (∀ i j : Fin ℓ, i ≠ j → j ≠ cycNext i → i ≠ cycNext j → L i ∩ L j = ∅) ∧
    (∀ i : Fin ℓ, 2 ≤ (L i).ncard ∧ (L i).ncard < Nat.card V) ∧
    (∑ i : Fin ℓ, (L i).ncard) = Nat.card V + ℓ ∧
    (∀ ⦃x y : V⦄, G.Adj x y → ∃! i : Fin ℓ, x ∈ L i ∧ y ∈ L i) ∧
    (∑ i : Fin ℓ, (G.induce (L i)).edgeSet.ncard) = G.edgeSet.ncard ∧
    (∀ i : Fin ℓ, ∀ e ∈ innerFaceEdges f,
      (∃ x ∈ L i, ∃ y ∈ L i, e = s(x, y)) ↔ e = s(v i, v (cycNext i))) := by
  classical
  have hℓ3 : 3 ≤ faceSize f := three_le_faceSize hO f
  obtain ⟨hv_inj, hv_adj, _, hv_edges, he_inj, hv_ind⟩ := innerFaceCycleVert_props hO f
  set ℓ := faceSize f; set v := innerFaceCycleVert hO f; set L := innerFaceLobe hO f
  let C_ext : Fin ℓ → Set V := fun i ↦ {w : V | ∃ hw : w ∉ Set.range v,
    compLobeIdx hO f ((G.induce (Set.range v)ᶜ).connectedComponentMk ⟨w, hw⟩) = i}
  have hL_eq : ∀ i, L i = {v i, v (cycNext i)} ∪ C_ext i := fun _ ↦ rfl
  have hC_disj : ∀ i, Disjoint (C_ext i) (Set.range v) := fun _ ↦
    Set.disjoint_left.mpr fun _ ⟨hw, _⟩ h ↦ hw h
  have hC_pw : Pairwise fun i j ↦ Disjoint (C_ext i) (C_ext j) := fun _ _ hij ↦
    Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ hij (h1.symm.trans h2)
  have h_mem_v : ∀ (a i : Fin ℓ), v a ∈ L i ↔ a = i ∨ a = cycNext i := fun a i ↦ by
    simp only [hL_eq, mem_union, mem_insert_iff, mem_singleton_iff, hv_inj.eq_iff, C_ext,
      mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim id fun ⟨hw, _⟩ ↦ (hw (mem_range_self a)).elim, Or.inl⟩
  have h_ends : ∀ i : Fin ℓ, v i ∈ L i ∧ v (cycNext i) ∈ L i := fun i ↦
    ⟨(h_mem_v i i).mpr (Or.inl rfl), (h_mem_v (cycNext i) i).mpr (Or.inr rfl)⟩
  have h_inter_range : ∀ i : Fin ℓ, L i ∩ Set.range v = {v i, v (cycNext i)} := fun i ↦ by
    ext x; simp only [mem_inter_iff, mem_range, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨hxL, a, hEq⟩ ↦ hEq ▸ ((h_mem_v a i).mp (hEq ▸ hxL)).imp (congrArg v) (congrArg v),
      fun h ↦ h.elim (fun hEq ↦ ⟨hEq ▸ (h_ends i).1, i, hEq.symm⟩)
        fun hEq ↦ ⟨hEq ▸ (h_ends i).2, cycNext i, hEq.symm⟩⟩
  have h_cov : (⋃ i : Fin ℓ, L i) = Set.univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    exact if hx : x ∈ Set.range v then let ⟨i, hi⟩ := hx; ⟨i, hi ▸ (h_ends i).1⟩
      else ⟨_, Or.inr ⟨hx, rfl⟩⟩
  have h_inter_pair : ∀ {i j : Fin ℓ}, i ≠ j →
      L i ∩ L j = ({v i, v (cycNext i)} : Set V) ∩ {v j, v (cycNext j)} := fun {i j} hij ↦ by
    ext x; simp only [hL_eq, mem_inter_iff, mem_union]
    have h1 : x ∈ ({v i, v (cycNext i)} : Set V) → x ∉ C_ext j := fun hx hC ↦
      Set.disjoint_left.mp (hC_disj j) hC (by rcases hx with rfl | rfl <;> exact mem_range_self _)
    have h2 : x ∈ ({v j, v (cycNext j)} : Set V) → x ∉ C_ext i := fun hx hC ↦
      Set.disjoint_left.mp (hC_disj i) hC (by rcases hx with rfl | rfl <;> exact mem_range_self _)
    have h3 : x ∈ C_ext i → x ∉ C_ext j := fun hx ↦ Set.disjoint_left.mp (hC_pw hij) hx
    tauto
  have h_inter_next : ∀ i : Fin ℓ, L i ∩ L (cycNext i) = {v (cycNext i)} := fun i ↦ by
    rw [h_inter_pair (cycNext_ne_self (by omega) i).symm]; ext x
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    refine ⟨?_, fun h ↦ ⟨Or.inr h, Or.inl h⟩⟩; rintro ⟨rfl | rfl, hEq | hEq⟩
    · exact (cycNext_ne_self (by omega) i (hv_inj hEq).symm).elim
    · exact (cycNext_cycNext_ne_self hℓ3 i (hv_inj hEq).symm).elim
    · rfl
    · rfl
  have h_inter_disj : ∀ i j : Fin ℓ, i ≠ j → j ≠ cycNext i → i ≠ cycNext j → L i ∩ L j = ∅ := by
    intro i j hij hjni hinj; rw [h_inter_pair hij]; ext x
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
    rintro ⟨rfl | rfl, hEq | hEq⟩
    · exact hij (hv_inj hEq)
    · exact hinj (hv_inj hEq)
    · exact hjni (hv_inj hEq).symm
    · exact hij (cycNext_injective (hv_inj hEq))
  have h_L_ncard : ∀ i : Fin ℓ, (L i).ncard = 2 + (C_ext i).ncard := fun i ↦ by
    rw [hL_eq, ncard_union_eq (Disjoint.symm ((hC_disj i).mono_right (by
      rintro _ (rfl | rfl) <;> exact mem_range_self _))),
      ncard_pair (hv_inj.ne (cycNext_ne_self (by omega) i).symm)]
  have h_bounds : ∀ i : Fin ℓ, 2 ≤ (L i).ncard ∧ (L i).ncard < Nat.card V := fun i ↦ by
    refine ⟨by rw [h_L_ncard]; omega, ncard_univ V ▸ ncard_lt_ncard
      (ssubset_iff_subset_not_subset.mpr ⟨subset_univ _, fun hsub ↦ ?_⟩) (toFinite _)⟩
    rcases (h_mem_v (cycNext (cycNext i)) i).mp (hsub (mem_univ _)) with hEq | hEq
    · exact cycNext_cycNext_ne_self hℓ3 i hEq
    · exact cycNext_ne_self (by omega) i (cycNext_injective hEq)
  have h_sum_V : (∑ i : Fin ℓ, (L i).ncard) = Nat.card V + ℓ := by
    have hC_union : (⋃ i : Fin ℓ, C_ext i) = (Set.range v)ᶜ := by
      ext x; simp only [mem_iUnion, C_ext, mem_ofPred_eq, mem_compl_iff]
      exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨_, hx, rfl⟩⟩
    have hrange_ncard : (Set.range v).ncard = ℓ := by
      rw [ncard_range_of_injective hv_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hpart : (Set.range v).ncard + (Set.range v)ᶜ.ncard = Nat.card V := by
      rw [← ncard_union_eq disjoint_compl_right, union_compl_self, ncard_univ]
    rw [Finset.sum_congr rfl fun i _ ↦ h_L_ncard i, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, sum_ncard_of_pairwise_disjoint hC_pw,
      hC_union]; omega
  have h_edge_unique : ∀ ⦃x y : V⦄, G.Adj x y → ∃! i : Fin ℓ, x ∈ L i ∧ y ∈ L i := by
    have h_ex : ∀ ⦃x y : V⦄, G.Adj x y → ∃ i : Fin ℓ, x ∈ L i ∧ y ∈ L i := by
      have hv_ext : ∀ (a : Fin ℓ) {y : V} (hy : y ∉ Set.range v), G.Adj (v a) y →
          ∃ i : Fin ℓ, v a ∈ L i ∧ y ∈ L i := fun a {y} hy hxy ↦
        let K := (G.induce (Set.range v)ᶜ).connectedComponentMk ⟨y, hy⟩
        ⟨compLobeIdx hO f K, (h_mem_v a _).mpr
          ((exists_compLobeIdx hO f K).choose_spec a ⟨y, ⟨hy, rfl⟩, hxy.symm⟩), Or.inr ⟨hy, rfl⟩⟩
      intro x y hxy; by_cases hx : x ∈ Set.range v <;> by_cases hy : y ∈ Set.range v
      · obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
        obtain ⟨i₀, hi₀⟩ := hv_edges ▸ hv_ind a b hxy
        rcases Sym2.eq_iff.mp hi₀.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          [exact ⟨i₀, h1 ▸ (h_ends i₀).1, h2 ▸ (h_ends i₀).2⟩;
           exact ⟨i₀, h1 ▸ (h_ends i₀).2, h2 ▸ (h_ends i₀).1⟩]
      · obtain ⟨a, rfl⟩ := hx; exact hv_ext a hy hxy
      · obtain ⟨b, rfl⟩ := hy; obtain ⟨i₀, h1, h2⟩ := hv_ext b hx hxy.symm; exact ⟨i₀, h2, h1⟩
      · have hK : (G.induce (Set.range v)ᶜ).connectedComponentMk ⟨x, hx⟩ =
            (G.induce (Set.range v)ᶜ).connectedComponentMk ⟨y, hy⟩ :=
          ConnectedComponent.eq.mpr (Adj.reachable (G := G.induce _) hxy)
        exact ⟨_, Or.inr ⟨hx, rfl⟩, Or.inr ⟨hy, congrArg _ hK.symm⟩⟩
    intro x y hxy; obtain ⟨i₀, hi₀⟩ := h_ex hxy; refine ⟨i₀, hi₀, fun j hj ↦ ?_⟩
    by_contra hij
    have hsub : (L j ∩ L i₀).Subsingleton := by
      by_cases h1 : i₀ = cycNext j
      · rw [h1, h_inter_next]; exact subsingleton_singleton
      · by_cases h2 : j = cycNext i₀
        · rw [inter_comm, h2, h_inter_next]; exact subsingleton_singleton
        · rw [h_inter_disj j i₀ hij h1 h2]; exact subsingleton_empty
    exact hxy.ne (hsub ⟨hj.1, hi₀.1⟩ ⟨hj.2, hi₀.2⟩)
  have h_sum_E : (∑ i : Fin ℓ, (G.induce (L i)).edgeSet.ncard) = G.edgeSet.ncard := by
    let E_part : Fin ℓ → Set (Sym2 V) := fun i ↦ {e ∈ G.edgeSet | ∀ z ∈ e, z ∈ L i}
    have hE_card : ∀ i : Fin ℓ, (G.induce (L i)).edgeSet.ncard = (E_part i).ncard := fun i ↦ by
      have himg : Sym2.map (Subtype.val : L i → V) '' (G.induce (L i)).edgeSet = E_part i := by
        ext e; induction e using Sym2.ind with | _ x y =>
        simp only [mem_image, E_part, mem_sep_iff, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
        refine ⟨?_, fun ⟨heG, hx, hy⟩ ↦ ⟨s(⟨x, hx⟩, ⟨y, hy⟩), by simpa using heG, rfl⟩⟩
        rintro ⟨e', he', hEq⟩; induction e' using Sym2.ind with | _ a b =>
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          [exact ⟨by simpa using he', a.2, b.2⟩;
           exact ⟨by simpa [Sym2.eq_swap] using he', b.2, a.2⟩]
      rw [← himg, ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
    have hE_unique : ∀ e ∈ G.edgeSet, ∃! i : Fin ℓ, e ∈ E_part i := fun e heG ↦ by
      induction e using Sym2.ind with | _ x y =>
      obtain ⟨i₀, hi₀, hu⟩ := h_edge_unique (by simpa using heG)
      simp only [E_part, mem_sep_iff, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
      exact ⟨i₀, ⟨heG, hi₀⟩, fun j ⟨_, hj⟩ ↦ hu j hj⟩
    have hE_disj : Pairwise fun i j ↦ Disjoint (E_part i) (E_part j) := fun i j hij ↦
      Set.disjoint_left.mpr fun e hei hej ↦ hij ((hE_unique e hei.1).unique hei hej)
    have hE_union : (⋃ i : Fin ℓ, E_part i) = G.edgeSet := by
      ext e; simp only [mem_iUnion]
      exact ⟨fun ⟨_, he⟩ ↦ he.1, fun heG ↦ ⟨_, (hE_unique e heG).choose_spec.1⟩⟩
    rw [Finset.sum_congr rfl fun i _ ↦ hE_card i,
      sum_ncard_of_pairwise_disjoint hE_disj, hE_union]
  have h_face_edge : ∀ i : Fin ℓ, ∀ e ∈ innerFaceEdges f,
      (∃ x ∈ L i, ∃ y ∈ L i, e = s(x, y)) ↔ e = s(v i, v (cycNext i)) := by
    intro i e he; rw [hv_edges] at he; obtain ⟨j, rfl⟩ := he
    refine ⟨?_, fun hEq ↦ hEq ▸ ⟨v i, (h_ends i).1, v (cycNext i), (h_ends i).2, rfl⟩⟩
    rintro ⟨x, hx, y, hy, hEq⟩; obtain ⟨k, _, hk_uniq⟩ := h_edge_unique (hv_adj j)
    have hi : i = k := by
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        [exact hk_uniq i ⟨hx, hy⟩; exact hk_uniq i ⟨hy, hx⟩]
    rw [hi.trans (hk_uniq j (h_ends j)).symm]
  exact ⟨hv_inj, hv_adj, hv_edges, he_inj, hv_ind, h_ends, h_inter_range, h_cov, h_inter_next,
    h_inter_disj, h_bounds, h_sum_V, h_edge_unique, h_sum_E, h_face_edge⟩

/-- **Cycle localization across peripheral lobes**: every simple cycle `c'` of `G` either contains
all boundary vertices `Set.range (innerFaceCycleVert hO f)` of `f` or has its entire vertex
support contained in a unique peripheral lobe `innerFaceLobe hO f i`. -/
theorem range_subset_or_existsUnique_innerFaceLobe_of_isCycle (hO : IsOuterplanarDrawing G ν γ)
    (f : InnerFace G ν γ) {u : V} {c' : G.Walk u u} (hc' : c'.IsCycle) :
    Set.range (innerFaceCycleVert hO f) ⊆ {x | x ∈ c'.support} ∨
      ∃! i : Fin (faceSize f), ∀ x ∈ c'.support, x ∈ innerFaceLobe hO f i := by
  classical
  obtain ⟨_, _, _, _, _, h_ends, _, h_cov, h_inter_next, h_inter_disj, _, _, h_edge_unique,
    _, _⟩ := innerFaceLobe_spec hO f
  set ℓ := faceSize f; set v := innerFaceCycleVert hO f; set L := innerFaceLobe hO f
  by_cases hsub : Set.range v ⊆ {x | x ∈ c'.support}
  · exact Or.inl hsub
  · right; obtain ⟨_, ⟨m, rfl⟩, hvm_not⟩ := not_subset.mp hsub
    change v m ∉ c'.support at hvm_not
    let LeftSet : ℕ → Set V := fun k ↦ ⋃ (d : ℕ) (_ : d < k), L (cycShift m d)
    let RightSet : ℕ → Set V := fun k ↦ ⋃ (d : ℕ) (_ : k ≤ d ∧ d < ℓ), L (cycShift m d)
    have hLR_inter : ∀ {k : ℕ}, 1 ≤ k → k < ℓ →
        LeftSet k ∩ RightSet k ⊆ {v m, v (cycShift m k)} := by
      intro k _ hkℓ x ⟨hxL, hxR⟩; simp only [LeftSet, RightSet, mem_iUnion] at hxL hxR
      obtain ⟨d₁, hd₁, hx1⟩ := hxL; obtain ⟨d₂, ⟨hd₂_ge, hd₂_lt⟩, hx2⟩ := hxR
      let i₁ := cycShift m d₁; let i₂ := cycShift m d₂
      have hi_ne : i₁ ≠ i₂ := fun hEq ↦ by have := cycShift_injOn m (by omega) hd₂_lt hEq; omega
      by_cases h12 : i₂ = cycNext i₁
      · have hd_eq := cycShift_injOn m hd₂_lt (by omega) (h12.trans (cycNext_cycShift m d₁))
        have hmem : x ∈ L i₁ ∩ L (cycNext i₁) := ⟨hx1, h12 ▸ hx2⟩
        rw [h_inter_next i₁, congrArg v ((cycNext_cycShift m d₁).trans (by
          rw [← hd_eq, show d₂ = k by omega]))] at hmem; exact Or.inr hmem
      · by_cases h21 : i₁ = cycNext i₂
        · have h21' := h21.trans (cycNext_cycShift m d₂)
          by_cases hd₂_end : d₂ + 1 < ℓ
          · have := cycShift_injOn m (by omega) hd₂_end h21'; omega
          · have hmem : x ∈ L i₂ ∩ L (cycNext i₂) := ⟨hx2, h21 ▸ hx1⟩
            rw [h_inter_next i₂, (cycNext_cycShift m d₂).trans
              (by rw [show d₂ + 1 = ℓ by omega, cycShift_self])] at hmem; exact Or.inl hmem
        · exact False.elim (by
            rw [← mem_empty_iff_false, ← h_inter_disj i₁ i₂ hi_ne h12 h21]; exact ⟨hx1, hx2⟩)
    have hLR_mem : ∀ k ≤ ℓ, ∀ w : V, w ∈ LeftSet k ∨ w ∈ RightSet k := fun k _ w ↦ by
      obtain ⟨j, hj⟩ := mem_iUnion.mp (h_cov ▸ mem_univ w)
      obtain ⟨d, hd_lt, rfl⟩ := exists_cycShift_eq m j
      exact if hdk : d < k then Or.inl (mem_iUnion₂.mpr ⟨d, hdk, hj⟩)
        else Or.inr (mem_iUnion₂.mpr ⟨d, ⟨by omega, hd_lt⟩, hj⟩)
    have hwalk_stay : ∀ {k : ℕ}, 1 ≤ k → k < ℓ → ∀ {a b : V} (p : G.Walk a b),
        (∀ z ∈ p.support, z ≠ v m ∧ z ≠ v (cycShift m k)) → a ∈ LeftSet k → b ∈ LeftSet k := by
      intro k hk1 hkℓ a b p hp ha; induction p with
      | nil => exact ha
      | @cons x y _ hxy _ ih =>
        have hx_ne := hp x (Walk.start_mem_support _)
        have hy_ne := hp y (List.mem_cons_of_mem _ (Walk.start_mem_support _))
        refine ih (fun w hw ↦ hp w (List.mem_cons_of_mem _ hw)) ?_
        rcases hLR_mem k (by omega) y with hyL | hyR
        · exact hyL
        · exfalso; obtain ⟨j, ⟨hja, hjb⟩, _⟩ := h_edge_unique hxy
          obtain ⟨d, hd_lt, rfl⟩ := exists_cycShift_eq m j
          by_cases hdk : d < k
          · rcases hLR_inter hk1 hkℓ ⟨mem_iUnion₂.mpr ⟨d, hdk, hjb⟩, hyR⟩ with hEq | hEq <;>
              [exact hy_ne.1 hEq; exact hy_ne.2 hEq]
          · rcases hLR_inter hk1 hkℓ ⟨ha, mem_iUnion₂.mpr ⟨d, ⟨by omega, hd_lt⟩, hja⟩⟩ with
              hEq | hEq <;> [exact hx_ne.1 hEq; exact hx_ne.2 hEq]
    obtain ⟨hC'_simp, _, hC'_mem, _⟩ := walk_cycle_to_simpleCycle_list hc'
    have hsplit : ∀ {k : ℕ}, 1 ≤ k → k < ℓ →
        (∀ z ∈ c'.support, z ∈ LeftSet k) ∨ (∀ z ∈ c'.support, z ∈ RightSet k) := by
      intro k hk1 hkℓ; by_contra hboth; push Not at hboth
      rcases hboth with ⟨⟨x, hx_supp, hx_notL⟩, ⟨y, hy_supp, hy_notR⟩⟩
      have hyL : y ∈ LeftSet k := (hLR_mem k (by omega) y).resolve_right hy_notR
      have hwk_LR : v (cycShift m k) ∈ LeftSet k ∧ v (cycShift m k) ∈ RightSet k := by
        refine ⟨mem_iUnion₂.mpr ⟨k - 1, by omega, ?_⟩,
          mem_iUnion₂.mpr ⟨k, ⟨le_rfl, hkℓ⟩, (h_ends _).1⟩⟩
        have hstep := (h_ends (cycShift m (k - 1))).2
        rwa [cycNext_cycShift, show k - 1 + 1 = k by omega] at hstep
      obtain ⟨P₁, _, _, _, hdisjV, hcovV, _, _⟩ := hC'_simp.split_at ((hC'_mem y).mpr hy_supp)
        ((hC'_mem x).mpr hx_supp) (fun hEq ↦ hx_notL (hEq ▸ hyL))
      have hsub_supp : ∀ {P : G.Walk y x}, (∀ z ∈ P.support, z ∈ c'.support.dropLast) →
          v (cycShift m k) ∉ P.support → False := fun {P} hP_sub hwk_not ↦
        hx_notL (hwalk_stay hk1 hkℓ P (fun z hz ↦
          ⟨fun hEq ↦ hvm_not (hEq ▸ (hC'_mem z).mp (hP_sub z hz)),
           fun hEq ↦ hwk_not (hEq ▸ hz)⟩) hyL)
      by_cases hwk1 : v (cycShift m k) ∈ P₁.support
      · refine hsub_supp (fun z hz ↦ (hcovV z).mpr (Or.inr hz)) fun h2 ↦ ?_
        rcases hdisjV _ hwk1 h2 with hEq | hEq <;>
          [exact hy_notR (hEq ▸ hwk_LR.2); exact hx_notL (hEq ▸ hwk_LR.1)]
      · exact hsub_supp (fun z hz ↦ (hcovV z).mpr (Or.inl hz)) hwk1
    cases c' with
    | nil => exact (hc'.not_nil Walk.Nil.nil).elim
    | @cons _ w _ huv p =>
      obtain ⟨i₀, ⟨hu₀, hw₀⟩, huniq⟩ := h_edge_unique huv
      have hu_supp : u ∈ (Walk.cons huv p).support := Walk.start_mem_support _
      have hw_supp : w ∈ (Walk.cons huv p).support :=
        List.mem_cons_of_mem _ (Walk.start_mem_support _)
      refine ⟨i₀, fun z hz ↦ ?_, fun j hj ↦ huniq j ⟨hj u hu_supp, hj w hw_supp⟩⟩
      by_contra hz_not
      obtain ⟨d₀, hd₀_lt, hd₀_eq⟩ := exists_cycShift_eq m i₀
      obtain ⟨jz, hjz⟩ := mem_iUnion.mp (h_cov ▸ mem_univ z)
      obtain ⟨dz, hdz_lt, rfl⟩ := exists_cycShift_eq m jz
      have hdz_ne : dz ≠ d₀ := fun hEq ↦ hz_not (hd₀_eq ▸ hEq ▸ hjz)
      have h_no_both : ∀ {k : ℕ} (hk1 : 1 ≤ k) (hkℓ : k < ℓ),
          ¬ (u ∈ LeftSet k ∧ u ∈ RightSet k ∧ w ∈ LeftSet k ∧ w ∈ RightSet k) := by
        rintro k hk1 hkℓ ⟨huL, huR, hwL, hwR⟩
        have hu_eq := (hLR_inter hk1 hkℓ ⟨huL, huR⟩).resolve_left fun e ↦ hvm_not (e ▸ hu_supp)
        have hw_eq := (hLR_inter hk1 hkℓ ⟨hwL, hwR⟩).resolve_left fun e ↦ hvm_not (e ▸ hw_supp)
        exact huv.ne (hu_eq.trans hw_eq.symm)
      by_cases hlt : dz < d₀
      · have hzL : z ∈ LeftSet d₀ := mem_iUnion₂.mpr ⟨dz, hlt, hjz⟩
        have hz_notR : z ∉ RightSet d₀ := fun hzR ↦ hz_not <|
          ((hLR_inter (by omega) hd₀_lt ⟨hzL, hzR⟩).resolve_left
            fun hEq ↦ hvm_not (hEq ▸ hz)).symm ▸ hd₀_eq ▸ (h_ends i₀).1
        have hallL := (hsplit (by omega) hd₀_lt).resolve_right fun hallR ↦ hz_notR (hallR z hz)
        exact h_no_both (by omega) hd₀_lt ⟨hallL u hu_supp,
          mem_iUnion₂.mpr ⟨d₀, ⟨le_rfl, hd₀_lt⟩, hd₀_eq.symm ▸ hu₀⟩, hallL w hw_supp,
          mem_iUnion₂.mpr ⟨d₀, ⟨le_rfl, hd₀_lt⟩, hd₀_eq.symm ▸ hw₀⟩⟩
      · have hkℓ : d₀ + 1 < ℓ := by omega
        have hzR : z ∈ RightSet (d₀ + 1) := mem_iUnion₂.mpr ⟨dz, ⟨by omega, hdz_lt⟩, hjz⟩
        have hz_notL : z ∉ LeftSet (d₀ + 1) := fun hzL ↦ hz_not <| by
          have hEq := (hLR_inter (by omega) hkℓ ⟨hzL, hzR⟩).resolve_left
            fun hEq ↦ hvm_not (hEq ▸ hz)
          rw [hEq, ← cycNext_cycShift, hd₀_eq]; exact (h_ends i₀).2
        have hallR := (hsplit (by omega) hkℓ).resolve_left fun hallL ↦ hz_notL (hallL z hz)
        exact h_no_both (by omega) hkℓ ⟨mem_iUnion₂.mpr ⟨d₀, by omega, hd₀_eq.symm ▸ hu₀⟩,
          hallR u hu_supp, mem_iUnion₂.mpr ⟨d₀, by omega, hd₀_eq.symm ▸ hw₀⟩, hallR w hw_supp⟩

/-- **Innerface isolation across peripheral lobes**: for any innerface `f' ≠ f`, there is a unique
peripheral lobe `L i` around `f` containing both endpoints of every incident edge of `f'`. -/
theorem existsUnique_innerFaceLobe_of_innerFace_ne (hO : IsOuterplanarDrawing G ν γ)
    {f f' : InnerFace G ν γ} (hne : f' ≠ f) :
    ∃! i : Fin (faceSize f), ∀ e ∈ innerFaceEdges f',
      ∃ x ∈ innerFaceLobe hO f i, ∃ y ∈ innerFaceLobe hO f i, G.Adj x y ∧ e = s(x, y) := by
  obtain ⟨_, hv_adj, _, hv_edges, _, _⟩ := innerFaceCycleVert_props hO f
  obtain ⟨_, c', C', hc', hC'_simp, hC'_eq, _, _, hedges', hinduced', hf'_in, _⟩ :=
    exists_bounding_cycle_of_innerFace hO f'
  obtain ⟨_, _, hC'_mem, hC'_edges⟩ := walk_cycle_to_simpleCycle_list hc'
  rw [← hC'_eq] at hC'_mem hC'_edges
  rcases range_subset_or_existsUnique_innerFaceLobe_of_isCycle hO f hc' with hspan | ⟨i₀, hi₀, hu⟩
  · exfalso
    obtain ⟨_, c₀, hc₀, _, hC₀_eq, _, _, hedges₀, _, hf_in, _⟩ := innerFaceCycleChoice_spec hO f
    have hce₀ := (walk_cycle_to_simpleCycle_list hc₀).2.2.2; rw [← hC₀_eq] at hce₀
    have hsub_ce : ChenYuPlanar.cycleEdgeSet (innerFaceCycleChoice hO f) ⊆
        ChenYuPlanar.cycleEdgeSet C' := by
      rw [hce₀, ← hedges₀, hv_edges, hC'_edges]; rintro _ ⟨i, rfl⟩
      exact hinduced' (hspan (mem_range_self i)) (hspan (mem_range_self (cycNext i))) (hv_adj i)
    have hcurve_sub : ChenYuPlanar.cycleCurve ν γ (innerFaceCycleChoice hO f) ⊆
        ChenYuPlanar.cycleCurve ν γ C' := fun z hz ↦ by
      rw [ChenYuPlanar.mem_cycleCurve_iff] at hz ⊢
      obtain ⟨a, b, hab, he, hzab⟩ := hz; exact ⟨a, b, hab, hsub_ce he, hzab⟩
    obtain ⟨z, hz⟩ := nonempty_innerFaceSet f
    have hz_fh : z ∈ TauCeti.filledHull (ChenYuPlanar.cycleCurve ν γ C') :=
      TauCeti.filledHull_mono hcurve_sub (TauCeti.mem_jordanInside_iff.mp (hf_in ▸ hz)).1
    have hz_not_J' : z ∉ ChenYuPlanar.cycleCurve ν γ C' := fun hzJ' ↦ by
      rw [ChenYuPlanar.mem_cycleCurve_iff] at hzJ'; obtain ⟨a, b, hab, _, hzab⟩ := hzJ'
      exact Set.disjoint_left.mp (disjoint_innerFaceSet_planarDrawingSet f) hz
        (mem_planarDrawingSet_iff.mpr (Or.inr ⟨a, b, hab, hzab⟩))
    exact Set.disjoint_left.mp (disjoint_innerFaceSet_of_ne hne)
      (hf'_in.symm ▸ TauCeti.mem_jordanInside_iff.mpr ⟨hz_fh, hz_not_J'⟩) hz
  · refine ⟨i₀, ?_, fun j hj ↦ hu j fun z hz ↦ ?_⟩
    · intro e he; rw [hedges', ← hC'_edges] at he; obtain ⟨r, hr_lt, rfl⟩ := he
      exact ⟨C'[r], hi₀ _ ((hC'_mem _).mp (List.getElem_mem hr_lt)),
        C'[(r + 1) % C'.length]'(Nat.mod_lt _ (by omega)),
        hi₀ _ ((hC'_mem _).mp (List.getElem_mem _)), hC'_simp.2.2 r hr_lt, rfl⟩
    · obtain ⟨r, hr_lt, rfl⟩ := List.mem_iff_getElem.mp ((hC'_mem z).mpr hz)
      have he : s(C'[r], C'[(r + 1) % C'.length]'(Nat.mod_lt _ (by omega))) ∈ innerFaceEdges f' :=
        by rw [hedges', ← hC'_edges]; exact ⟨r, hr_lt, rfl⟩
      obtain ⟨_, hx, _, hy, _, hEq⟩ := hj _ he
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption

/-- **Connectivity and cut-vertex freedom on peripheral lobes**: if `G` is connected, every
induced peripheral lobe `G.induce (innerFaceLobe hO f i)` is connected; if moreover `G` has no
cut-vertices, then no peripheral lobe has a cut-vertex. -/
theorem connected_and_not_isCutVertex_induce_innerFaceLobe (hO : IsOuterplanarDrawing G ν γ)
    (f : InnerFace G ν γ) (hconn : G.Connected) (i : Fin (faceSize f)) :
    (G.induce (innerFaceLobe hO f i)).Connected ∧
      ((∀ w : V, ¬ G.IsCutVertex w) →
        ∀ z : innerFaceLobe hO f i, ¬ (G.induce (innerFaceLobe hO f i)).IsCutVertex z) := by
  classical
  have hℓ3 : 3 ≤ faceSize f := three_le_faceSize hO f
  obtain ⟨hv_inj, hv_adj, _, _, _, h_ends, _, _, h_inter_next, h_inter_disj, _, _, h_edge_unique,
    _, _⟩ := innerFaceLobe_spec hO f
  set v := innerFaceCycleVert hO f; set L := innerFaceLobe hO f
  have hbdy : ∀ {x y : V}, G.Adj x y → x ∈ L i → y ∉ L i → x = v i ∨ x = v (cycNext i) := by
    intro x y hxy hxL hyL; obtain ⟨j, ⟨hjx, hjy⟩, _⟩ := h_edge_unique hxy
    have hij : i ≠ j := fun hEq ↦ hyL (hEq ▸ hjy)
    by_cases h1 : j = cycNext i
    · have hmem : x ∈ L i ∩ L (cycNext i) := ⟨hxL, h1 ▸ hjx⟩
      rw [h_inter_next i] at hmem; exact Or.inr (mem_singleton_iff.mp hmem)
    · by_cases h2 : i = cycNext j
      · have hmem : x ∈ L j ∩ L (cycNext j) := ⟨hjx, h2 ▸ hxL⟩
        rw [h_inter_next j, ← h2] at hmem; exact Or.inl (mem_singleton_iff.mp hmem)
      · exact False.elim (by
          rw [← mem_empty_iff_false, ← h_inter_disj i j hij h1 h2]; exact ⟨hxL, hjx⟩)
  have hproj_walk : ∀ (u₀ : V), (u₀ = v i ∨ u₀ = v (cycNext i)) →
      ∀ {a b : V} (p : G.Walk a b), ∃ (a' b' : V) (q : G.Walk a' b'),
        a' = (if a ∈ L i then a else u₀) ∧ b' = (if b ∈ L i then b else u₀) ∧
        ∀ w ∈ q.support, w ∈ L i ∧ (w ∈ p.support ∨ w = u₀) := by
    intro u₀ hu₀ a b p
    have hu₀_L : u₀ ∈ L i := by
      rcases hu₀ with rfl | rfl <;> [exact (h_ends i).1; exact (h_ends i).2]
    have hadj_u₀ : ∀ {x : V}, (x = v i ∨ x = v (cycNext i)) → x = u₀ ∨ G.Adj x u₀ := by
      rintro x (rfl | rfl) <;> rcases hu₀ with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (hv_adj i)
      · exact Or.inr (hv_adj i).symm
      · exact Or.inl rfl
    induction p with
    | @nil a =>
      refine ⟨_, _, Walk.nil, rfl, rfl, ?_⟩
      simp only [Walk.support_nil, List.mem_singleton, forall_eq]
      split_ifs with ha <;> [exact ⟨ha, Or.inl rfl⟩; exact ⟨hu₀_L, Or.inr rfl⟩]
    | @cons x y b hxy _ ih =>
      obtain ⟨y', b', q_tail, hy', hb', hq_tail⟩ := ih
      have hstep : (if x ∈ L i then x else u₀) = y' ∨ G.Adj (if x ∈ L i then x else u₀) y' := by
        rw [hy']; split_ifs with hxL hyL hyL
        · exact Or.inr hxy
        · exact hadj_u₀ (hbdy hxy hxL hyL)
        · exact (hadj_u₀ (hbdy hxy.symm hyL hxL)).imp Eq.symm Adj.symm
        · exact Or.inl rfl
      rcases hstep with hEq | hAdj
      · exact ⟨y', b', q_tail, hEq.symm, hb', fun w hw ↦
          let ⟨hwL, hwp⟩ := hq_tail w hw; ⟨hwL, hwp.imp (List.mem_cons_of_mem _) id⟩⟩
      · refine ⟨_, b', Walk.cons hAdj q_tail, rfl, hb', fun w hw ↦ ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · split_ifs with hxL <;>
            [exact ⟨hxL, Or.inl (Walk.start_mem_support _)⟩; exact ⟨hu₀_L, Or.inr rfl⟩]
        · exact let ⟨hwL, hwp⟩ := hq_tail w hw'; ⟨hwL, hwp.imp (List.mem_cons_of_mem _) id⟩
  have hwalk_to_induce : ∀ {a b : V} (ha : a ∈ L i) (hb : b ∈ L i) (q : G.Walk a b),
      (∀ w ∈ q.support, w ∈ L i) → (G.induce (L i)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b ha hb q hq; induction q with
    | nil => rfl
    | @cons x y _ hxy _ ih =>
      have hy : y ∈ L i := hq y (List.mem_cons_of_mem _ (Walk.start_mem_support _))
      have hxyL : (G.induce (L i)).Adj ⟨x, ha⟩ ⟨y, hy⟩ := hxy
      exact hxyL.reachable.trans (ih hy hb fun w hw ↦ hq w (List.mem_cons_of_mem _ hw))
  refine ⟨connected_of_forall_reachable (h_ends i).1 fun ⟨y, hy⟩ ↦ ?_, fun hno_cut z ↦ ?_⟩
  · obtain ⟨p⟩ := hconn.preconnected (v i) y
    obtain ⟨a', b', q, ha', hb', hq⟩ := hproj_walk (v i) (Or.inl rfl) p
    rw [ite_eq_left_iff.mpr fun h ↦ (h (h_ends i).1).elim] at ha'
    rw [ite_eq_left_iff.mpr fun h ↦ (h hy).elim] at hb'
    subst ha'; subst hb'; exact hwalk_to_induce (h_ends i).1 hy q fun w hw ↦ (hq w hw).1
  · refine SimpleGraph.not_isCutVertex_induce_of_exists_walk (fun x _ a ha b hb hax hbx ↦ ?_) z
    obtain ⟨p, hp_not⟩ := (hconn.preconnected a b).exists_walk_notMem_support_of_not_isCutVertex
      (hno_cut x) hax hbx
    let u₀ : V := if x = v i then v (cycNext i) else v i
    have hu₀_ends : u₀ = v i ∨ u₀ = v (cycNext i) := by
      dsimp [u₀]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    have hu₀_ne : u₀ ≠ x := by
      dsimp [u₀]; split_ifs with hEq
      · rw [hEq]; exact hv_inj.ne (cycNext_ne_self (by omega) i)
      · exact Ne.symm hEq
    obtain ⟨a', b', q, ha', hb', hq⟩ := hproj_walk u₀ hu₀_ends p
    rw [ite_eq_left_iff.mpr fun h ↦ (h ha).elim] at ha'
    rw [ite_eq_left_iff.mpr fun h ↦ (h hb).elim] at hb'; subst ha'; subst hb'
    exact ⟨q, fun w hw ↦ let ⟨hwL, hwp⟩ := hq w hw
      ⟨hwL, hwp.elim (fun h hEq ↦ hp_not (hEq ▸ h)) fun hEq ↦ hEq ▸ hu₀_ne⟩⟩

/-- **2-connectivity preservation on non-trivial peripheral lobes**: if `G.IsVertexConnected 2`
and `3 ≤ (innerFaceLobe hO f i).ncard`, then
`(G.induce (innerFaceLobe hO f i)).IsVertexConnected 2`. -/
theorem isVertexConnected_two_induce_innerFaceLobe (hO : IsOuterplanarDrawing G ν γ)
    (f : InnerFace G ν γ) (h2 : G.IsVertexConnected 2)
    {i : Fin (faceSize f)} (hcard : 3 ≤ (innerFaceLobe hO f i).ncard) :
    (G.induce (innerFaceLobe hO f i)).IsVertexConnected 2 := by
  rw [SimpleGraph.isVertexConnected_two_iff] at h2 ⊢
  obtain ⟨hconn_L, hcut_L⟩ := connected_and_not_isCutVertex_induce_innerFaceLobe hO f h2.2.1 i
  refine ⟨?_, hconn_L, hcut_L h2.2.2⟩
  rw [ENat.card_eq_coe_natCard, Nat.card_coe_set_eq]; exact_mod_cast hcard

/-- **Peripheral lobe decomposition theorem**: around any innerface `f` of size `ℓ = faceSize f`
in a finite outerplanar plane drawing `(ν, γ)` of `G`, there exist cyclic boundary vertices
`v : Fin ℓ → V` and peripheral vertex lobes `L : Fin ℓ → Set V` satisfying all boundary,
intersection, cardinality, and edge-partition properties. -/
theorem innerFace_peripheral_decomposition (hO : IsOuterplanarDrawing G ν γ)
    (f : InnerFace G ν γ) :
    ∃ (v : Fin (faceSize f) → V) (L : Fin (faceSize f) → Set V),
      Injective v ∧ (∀ i : Fin (faceSize f), G.Adj (v i) (v (cycNext i))) ∧
      innerFaceEdges f = Set.range (fun i : Fin (faceSize f) ↦ s(v i, v (cycNext i))) ∧
      Injective (fun i : Fin (faceSize f) ↦ s(v i, v (cycNext i))) ∧
      (∀ a b : Fin (faceSize f), G.Adj (v a) (v b) → s(v a, v b) ∈ innerFaceEdges f) ∧
      (∀ i : Fin (faceSize f), v i ∈ L i ∧ v (cycNext i) ∈ L i) ∧
      (∀ i : Fin (faceSize f), L i ∩ Set.range v = {v i, v (cycNext i)}) ∧
      (⋃ i : Fin (faceSize f), L i) = Set.univ ∧
      (∀ i : Fin (faceSize f), L i ∩ L (cycNext i) = {v (cycNext i)}) ∧
      (∀ i j : Fin (faceSize f), i ≠ j → j ≠ cycNext i → i ≠ cycNext j → L i ∩ L j = ∅) ∧
      (∀ i : Fin (faceSize f), 2 ≤ (L i).ncard ∧ (L i).ncard < Nat.card V) ∧
      (∑ i : Fin (faceSize f), (L i).ncard) = Nat.card V + faceSize f ∧
      (∀ ⦃x y : V⦄, G.Adj x y → ∃! i : Fin (faceSize f), x ∈ L i ∧ y ∈ L i) ∧
      (∑ i : Fin (faceSize f), (G.induce (L i)).edgeSet.ncard) = G.edgeSet.ncard ∧
      (∀ i : Fin (faceSize f), ∀ e ∈ innerFaceEdges f,
        (∃ x ∈ L i, ∃ y ∈ L i, e = s(x, y)) ↔ e = s(v i, v (cycNext i))) :=
  ⟨innerFaceCycleVert hO f, innerFaceLobe hO f, innerFaceLobe_spec hO f⟩

end OuterplanarLobes

end PeripheralLobes

/-! ### 3. Weak dual graph and its acyclicity -/

section WeakDual

variable {V : Type*}

/-- The **weak dual graph** of a planar graph drawing `(ν, γ)` in `ℂ`: the simple graph on
`InnerFace G ν γ` in which two distinct innerfaces are adjacent if and only if they share at least
one incident edge. -/
@[expose]
def weakDual (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    SimpleGraph (InnerFace G ν γ) where
  Adj f₁ f₂ := f₁ ≠ f₂ ∧ (innerFaceEdges f₁ ∩ innerFaceEdges f₂).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Set.inter_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Explicit definition of `weakDual`. -/
theorem weakDual_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    weakDual G ν γ =
      { Adj := fun f₁ f₂ ↦ f₁ ≠ f₂ ∧ (innerFaceEdges f₁ ∩ innerFaceEdges f₂).Nonempty
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Set.inter_comm _ _ ▸ h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization in `weakDual G ν γ`. -/
@[simp, grind =]
theorem weakDual_adj {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {f₁ f₂ : InnerFace G ν γ} :
    (weakDual G ν γ).Adj f₁ f₂ ↔
      f₁ ≠ f₂ ∧ (innerFaceEdges f₁ ∩ innerFaceEdges f₂).Nonempty := Iff.rfl

/-- **Acyclicity of the weak dual graph**: for any finite outerplanar plane drawing `(ν, γ)` of
`G`, its weak dual graph `weakDual G ν γ` is acyclic. -/
theorem isAcyclic_weakDual [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) :
    (weakDual G ν γ).IsAcyclic := by
  classical
  intro f₀ cw hcw
  have hlen3 : 3 ≤ cw.length := hcw.three_le_length
  cases cw with
  | nil => exact hcw.not_nil Walk.Nil.nil
  | @cons _ f₁ _ h01 p =>
    have hrev_len : 2 ≤ p.reverse.length := by
      rw [Walk.length_reverse]; simp only [Walk.length_cons] at hlen3; omega
    have hrev_nodup : p.reverse.support.Nodup := by
      rw [Walk.support_reverse]; exact List.nodup_reverse.mpr
        (by simpa only [Walk.support_cons, List.tail_cons] using hcw.support_nodup)
    cases hrev : p.reverse with
    | nil => simp [hrev] at hrev_len
    | @cons _ f₂ _ h02 q =>
      rw [hrev] at hrev_len hrev_nodup
      rcases List.nodup_cons.mp hrev_nodup with ⟨hf₀_not_q, hq_nodup⟩
      have hf₂_ne_f₁ : f₂ ≠ f₁ := by
        rintro rfl; cases q with
        | nil => simp at hrev_len
        | @cons _ _ _ _ r => exact (List.nodup_cons.mp hq_nodup).1 (Walk.end_mem_support r)
      obtain ⟨_, hv_adj, hv_edges, _, _, _, _, _, _, _, _, _, h_edge_unique, _, h_face_edge⟩ :=
        innerFaceLobe_spec hO f₀
      let idxOf : ∀ f' : InnerFace G ν γ, f' ≠ f₀ → Fin (faceSize f₀) := fun f' hf' ↦
        (existsUnique_innerFaceLobe_of_innerFace_ne hO hf').choose
      have hidx_spec : ∀ (f' : InnerFace G ν γ) (hf' : f' ≠ f₀),
          ∀ e ∈ innerFaceEdges f', ∃ x ∈ innerFaceLobe hO f₀ (idxOf f' hf'),
            ∃ y ∈ innerFaceLobe hO f₀ (idxOf f' hf'), G.Adj x y ∧ e = s(x, y) := fun f' hf' ↦
        (existsUnique_innerFaceLobe_of_innerFace_ne hO hf').choose_spec.1
      have hwalk_idx : ∀ {a b : InnerFace G ν γ} (r : (weakDual G ν γ).Walk a b)
          (hr : ∀ w ∈ r.support, w ≠ f₀) (ha : a ≠ f₀) (hb : b ≠ f₀),
          idxOf a ha = idxOf b hb := by
        intro a b r hr ha hb; induction r with
        | nil => rfl
        | @cons x y _ hxy _ ih =>
          have hy : y ≠ f₀ := hr y (List.mem_cons_of_mem _ (Walk.start_mem_support _))
          obtain ⟨_, e, hex, hey⟩ := hxy
          obtain ⟨x₁, hx₁, y₁, hy₁, hxy₁, rfl⟩ := hidx_spec x ha e hex
          obtain ⟨x₂, hx₂, y₂, hy₂, _, hEq⟩ := hidx_spec y hy s(x₁, y₁) hey
          obtain ⟨k, _, hk_uniq⟩ := h_edge_unique hxy₁
          have hk2 : idxOf y hy = k := by
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              [exact hk_uniq _ ⟨hx₂, hy₂⟩; exact hk_uniq _ ⟨hy₂, hx₂⟩]
          exact ((hk_uniq _ ⟨hx₁, hy₁⟩).trans hk2.symm).trans
            (ih (fun w hw ↦ hr w (List.mem_cons_of_mem _ hw)) hy hb)
      have hf₁_ne : f₁ ≠ f₀ := h01.1.symm; have hf₂_ne : f₂ ≠ f₀ := h02.1.symm
      have hidx_eq : idxOf f₂ hf₂_ne = idxOf f₁ hf₁_ne :=
        hwalk_idx q (fun w hw hEq ↦ hf₀_not_q (hEq ▸ hw)) hf₂_ne hf₁_ne
      let i₀ := idxOf f₁ hf₁_ne
      let e₀ := s(innerFaceCycleVert hO f₀ i₀, innerFaceCycleVert hO f₀ (cycNext i₀))
      have he₀_f₀ : e₀ ∈ innerFaceEdges f₀ := by rw [hv_edges]; exact ⟨i₀, rfl⟩
      have he₀_f₁ : e₀ ∈ innerFaceEdges f₁ := by
        obtain ⟨e₁, he₁_0, he₁_1⟩ := h01.2
        obtain ⟨x, hx, y, hy, _, hEq⟩ := hidx_spec f₁ hf₁_ne e₁ he₁_1
        rw [show e₀ = e₁ from ((h_face_edge i₀ e₁ he₁_0).mp ⟨x, hx, y, hy, hEq⟩).symm]
        exact he₁_1
      have he₀_f₂ : e₀ ∈ innerFaceEdges f₂ := by
        obtain ⟨e₂, he₂_0, he₂_2⟩ := h02.2
        obtain ⟨x, hx, y, hy, _, hEq⟩ := hidx_spec f₂ hf₂_ne e₂ he₂_2; rw [hidx_eq] at hx hy
        rw [show e₀ = e₂ from ((h_face_edge i₀ e₂ he₂_0).mp ⟨x, hx, y, hy, hEq⟩).symm]
        exact he₂_2
      obtain ⟨_, c₀, hc₀, hC₀_simp, hC₀_eq, _, _, hedges₀, _⟩ := innerFaceCycleChoice_spec hO f₀
      have hce₀ := (walk_cycle_to_simpleCycle_list hc₀).2.2.2; rw [← hC₀_eq] at hce₀
      have he₀_C₀ : e₀ ∈ ChenYuPlanar.cycleEdgeSet (innerFaceCycleChoice hO f₀) := by
        rw [hce₀, ← hedges₀]; exact he₀_f₀
      obtain ⟨_, _, _, _, htwo⟩ :=
        edge_on_cycleCurve_two_side_faces hO.isPlanarDrawing hC₀_simp (hv_adj i₀) he₀_C₀
      rcases htwo f₀.1 he₀_f₀.2 with h0 | h0 <;> rcases htwo f₁.1 he₀_f₁.2 with h1 | h1 <;>
        rcases htwo f₂.1 he₀_f₂.2 with h2 | h2 <;>
        first
        | exact hf₁_ne (Subtype.ext (h1.trans h0.symm))
        | exact hf₂_ne (Subtype.ext (h2.trans h0.symm))
        | exact hf₂_ne_f₁ (Subtype.ext (h2.trans h1.symm))

end WeakDual

end Papers.arxiv_2310_00557
