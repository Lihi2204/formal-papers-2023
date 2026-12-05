module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksander J. Cianciara, Zachary Coleman,
   S. James Gates, Youngik Tom Lee, Ziyang Zhang, "$\cal N$=2 SUSY and the
   Hexipentisteriruncicantitruncated 7-Simplex", arXiv:2304.09830 (v1),
   https://arxiv.org/abs/2304.09830v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2304_09830.Defs
public import Papers.arxiv_2304_09830.SupermultipletDefs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Permutahedron Coloring, Magic Number $\mathcal{G}_{(3)} = 12$, and Rectified Cuboctahedron

This module formalizes Section 1.1 of `arXiv:2304.09830v1` under standard Lean axioms:
1. **Permutahedron Counts & Bruhat Distance** (`main.tex:1004, 1052, 1075`): `card_perm_fin`,
   `permutahedronGraph_degree`, `permutahedronGraph_card_edgeFinset`, `permutahedronGraph4_counts`,
   `permutahedronGraph8_counts`, `permutahedronGraph_connected`,
   `permutahedronGraph_dist_eq_permInvDist`.
2. **Square-Face Placement ($\mathcal{G}_{(3)} = 4$)** (`main.tex:1059-1062, 1077-1078`):
   `squareFaceLabel4`, `squareFace4_card`, `biUnion_squareFace4`, `squareFace4_dist_multiset`,
   `squareFaceLabel4_hasConstantG3`, `exists_adj_squareFaceLabel4_eq`.
3. **Supermultiplet Quartets ($\mathcal{G}_{(3)} = 12$)** (`main.tex:1072-1078, 1119`):
   `quartetColoring4`, `quartetColoring4_isRestrictedColoring`, `g3_le_twelve_of_card_four`,
   `g3_le_twelve_of_isRestrictedColoring_fin6`.
4. **Permutahedron & Cuboctahedron Restricted Chromatic Numbers & $2 \times 3 = 6$ Recoloring**
   (`main.tex:1081-1135`): `parityColoring4`, `permutahedronGraph4_restrictedChromaticNumber`,
   `card_alternatingGroup_fin4`, `cuboctahedronColoring`,
   `cuboctahedronGraph_restrictedChromaticNumber`,
   `recoloredPermutahedronColoring4_eq_quartetColoring4`.
-/

public section

namespace Papers.arxiv_2304_09830

/-! ### 1. Permutahedron Vertex/Degree/Edge Counts and Weak Right Bruhat Distance -/

/-- The order-$d$ permutahedron has $d!$ vertices. -/
theorem card_perm_fin (d : ℕ) : Fintype.card (Equiv.Perm (Fin d)) = d.factorial := by
  rw [Fintype.card_perm, Fintype.card_fin]
private lemma adjacentSwap_injective (d : ℕ) : Function.Injective (adjacentSwap (d := d)) := by
  intro i j h
  have hi := congrArg (fun σ : Equiv.Perm (Fin d) ↦ (σ ⟨i.val, by omega⟩).val) h
  simp only [adjacentSwap_def, Equiv.swap_apply_left] at hi
  by_cases hij : i.val = j.val
  · exact Fin.ext hij
  · by_cases hij1 : i.val = j.val + 1
    · have heq : (⟨i.val, by omega⟩ : Fin d) = ⟨j.val + 1, by omega⟩ := Fin.ext hij1
      rw [heq, Equiv.swap_apply_right] at hi; simp only at hi; omega
    · rw [Equiv.swap_apply_of_ne_of_ne (fun e ↦ hij (Fin.mk.inj e))
        (fun e ↦ hij1 (Fin.mk.inj e))] at hi; simp only at hi; omega

/-- Every vertex of `permutahedronGraph d` has degree $d - 1$. -/
theorem permutahedronGraph_degree {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    (permutahedronGraph d).degree σ = d - 1 := by
  have hnbhd : (permutahedronGraph d).neighborFinset σ =
      Finset.univ.image (fun i : Fin (d - 1) ↦ σ * adjacentSwap i) := by
    ext τ; simp only [SimpleGraph.mem_neighborFinset, permutahedronGraph_adj, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbhd,
    Finset.card_image_of_injective _ fun _ _ hij ↦ adjacentSwap_injective d (mul_left_cancel hij)]
  simp
/-- The 1-skeleton `permutahedronGraph d` is $(d - 1)$-regular. -/
theorem permutahedronGraph_isRegularOfDegree (d : ℕ) :
    (permutahedronGraph d).IsRegularOfDegree (d - 1) := fun σ ↦ permutahedronGraph_degree σ
/-- The edge count of `permutahedronGraph d` is $d! (d - 1) / 2$. -/
theorem permutahedronGraph_card_edgeFinset (d : ℕ) :
    (permutahedronGraph d).edgeFinset.card = d.factorial * (d - 1) / 2 := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (permutahedronGraph d)
  simp only [permutahedronGraph_degree, Finset.sum_const, Finset.card_univ,
    card_perm_fin, smul_eq_mul] at hsum; omega
/-- The order-4 permutahedron (truncated octahedron) has `24` vertices and `36` edges. -/
theorem permutahedronGraph4_counts :
    Fintype.card (Equiv.Perm (Fin 4)) = 24 ∧ (permutahedronGraph 4).edgeFinset.card = 36 := by
  rw [card_perm_fin, permutahedronGraph_card_edgeFinset]; decide
/-- The order-8 permutahedron has `40320` vertices and `141120` edges. -/
theorem permutahedronGraph8_counts : Fintype.card (Equiv.Perm (Fin 8)) = 40320 ∧
    (permutahedronGraph 8).edgeFinset.card = 141120 := by
  rw [card_perm_fin, permutahedronGraph_card_edgeFinset]; decide

/-- Weak Bruhat distance `permInvDist π σ` equals Coxeter length of `π⁻¹ * σ`. -/
theorem permInvDist_eq_coxeterLength {d : ℕ} (π σ : Equiv.Perm (Fin d)) :
    permInvDist π σ = (TauCeti.permCoxeterSystem d).length (π⁻¹ * σ) := by
  rw [permInvDist_def, Finset.inversions_univ, TauCeti.permCoxeterSystem_length_eq_card_inversion]
private lemma coxeterLength_le_walk_length {d : ℕ} {π σ : Equiv.Perm (Fin d)}
    (p : (permutahedronGraph d).Walk π σ) :
    (TauCeti.permCoxeterSystem d).length (π⁻¹ * σ) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u v w hadj q ih =>
    obtain ⟨i, rfl⟩ := (permutahedronGraph_adj u v).mp hadj
    have hmul :
        u⁻¹ * w = (TauCeti.permCoxeterSystem d).simple i * ((u * adjacentSwap i)⁻¹ * w) := by
      rw [← adjacentSwap_eq_permCoxeterSystem_simple]; group
    rw [hmul, SimpleGraph.Walk.length_cons]
    have hle := (TauCeti.permCoxeterSystem d).length_mul_le
      ((TauCeti.permCoxeterSystem d).simple i) ((u * adjacentSwap i)⁻¹ * w)
    rw [(TauCeti.permCoxeterSystem d).length_simple] at hle; omega
private lemma exists_walk_of_coxeterWord {d : ℕ} (ω : List (Fin (d - 1)))
    (π : Equiv.Perm (Fin d)) :
    ∃ p : (permutahedronGraph d).Walk π (π * (TauCeti.permCoxeterSystem d).wordProd ω),
      p.length = ω.length := by
  induction ω generalizing π with
  | nil => exact ⟨SimpleGraph.Walk.nil.copy rfl (by simp), by simp⟩
  | cons i ω' ih =>
    have hadj := (permutahedronGraph_adj π (π * adjacentSwap i)).mpr ⟨i, rfl⟩
    obtain ⟨q, hq⟩ := ih (π * adjacentSwap i)
    have hmul : π * adjacentSwap i * (TauCeti.permCoxeterSystem d).wordProd ω' =
        π * (TauCeti.permCoxeterSystem d).wordProd (i :: ω') := by
      simp [adjacentSwap_eq_permCoxeterSystem_simple, mul_assoc]
    exact ⟨(SimpleGraph.Walk.cons hadj q).copy rfl hmul, by simp [hq]⟩

/-- Every pair of vertices in `permutahedronGraph d` is reachable. -/
theorem permutahedronGraph_reachable {d : ℕ} (π σ : Equiv.Perm (Fin d)) :
    (permutahedronGraph d).Reachable π σ := by
  obtain ⟨ω, _, hω⟩ := (TauCeti.permCoxeterSystem d).exists_isReduced (π⁻¹ * σ)
  obtain ⟨p, _⟩ := exists_walk_of_coxeterWord ω π
  exact ⟨p.copy rfl (by rw [← hω]; group)⟩
/-- The permutahedron graph `permutahedronGraph d` is connected for every `d`. -/
theorem permutahedronGraph_connected (d : ℕ) : (permutahedronGraph d).Connected where
  preconnected π σ := permutahedronGraph_reachable π σ
  nonempty := ⟨1⟩
/-- Graph distance in `permutahedronGraph d` equals weak Bruhat distance `permInvDist`. -/
theorem permutahedronGraph_dist_eq_permInvDist {d : ℕ} (π σ : Equiv.Perm (Fin d)) :
    (permutahedronGraph d).dist π σ = permInvDist π σ := by
  rw [permInvDist_eq_coxeterLength]; apply le_antisymm
  · obtain ⟨ω, hred, hω⟩ := (TauCeti.permCoxeterSystem d).exists_isReduced (π⁻¹ * σ)
    obtain ⟨p, hp⟩ := exists_walk_of_coxeterWord ω π
    have htarget : π * (TauCeti.permCoxeterSystem d).wordProd ω = σ := by rw [← hω]; group
    calc (permutahedronGraph d).dist π σ
      _ ≤ (p.copy rfl htarget).length := SimpleGraph.dist_le _
      _ = ω.length := by simpa using hp
      _ = (TauCeti.permCoxeterSystem d).length (π⁻¹ * σ) := by rw [hω, hred.eq]
  · obtain ⟨q, hq⟩ := (permutahedronGraph_reachable π σ).exists_walk_length_eq_dist
    rw [← hq]; exact coxeterLength_le_walk_length q
/-- On `permutahedronGraph d`, `g3Sum` coincides with the Bruhat `intraCorrelator`. -/
theorem g3Sum_permutahedronGraph_eq_intraCorrelator {d : ℕ}
    (S : Finset (Equiv.Perm (Fin d))) (v : Equiv.Perm (Fin d)) :
    g3Sum (permutahedronGraph d) S v = intraCorrelator S v := by
  rw [g3Sum_def, intraCorrelator_def]
  exact Finset.sum_congr rfl fun w _ ↦ permutahedronGraph_dist_eq_permInvDist v w

/-! ### Explicit Coset Coordinates on $S_4$ and $A_4$ -/

private lemma filter_univ_eq_map {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : β → Prop) [DecidablePred P] [DecidablePred (fun a ↦ P (e a))] :
    (Finset.univ.filter P) = (Finset.univ.filter fun a ↦ P (e a)).map e.toEmbedding := by
  ext b; rw [Finset.mem_filter, Finset.mem_map_equiv, Finset.mem_filter]; simp [e.apply_symm_apply]
private lemma sum_filter_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : β → Prop) [DecidablePred P] [DecidablePred (fun a ↦ P (e a))] (f : β → ℕ) :
    (∑ b ∈ Finset.univ.filter P, f b) = ∑ a ∈ Finset.univ.filter (fun a ↦ P (e a)), f (e a) := by
  rw [filter_univ_eq_map e P, Finset.sum_map]; rfl
private lemma map_erase_filter_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (P : β → Prop) [DecidablePred P]
    [DecidablePred (fun a ↦ P (e a))] (a₀ : α) (f : β → ℕ) :
    (((Finset.univ.filter P).erase (e a₀)).val.map f) =
      (((Finset.univ.filter fun a ↦ P (e a)).erase a₀).val.map fun a ↦ f (e a)) := by
  rw [filter_univ_eq_map e P]
  have herase := (Finset.map_erase e.toEmbedding (Finset.univ.filter fun a ↦ P (e a)) a₀).symm
  simp only [Equiv.coe_toEmbedding] at herase; rw [herase, Finset.map_val, Multiset.map_map]; rfl
private lemma adjacentSwap_sign {d : ℕ} (i : Fin (d - 1)) :
    Equiv.Perm.sign (adjacentSwap (d := d) i) = -1 := by
  rw [adjacentSwap_def, Equiv.Perm.sign_swap]; intro h; have hv := congrArg Fin.val h; simp at hv
private def rep4Table : Fin 6 → Fin 4 → Fin 4
  | 0 => ![0, 1, 2, 3] | 1 => ![0, 2, 3, 1] | 2 => ![0, 3, 1, 2]
  | 3 => ![0, 1, 3, 2] | 4 => ![0, 3, 2, 1] | 5 => ![0, 2, 1, 3]
private def perm4Fun (p : Fin 6 × Fin 4) (i : Fin 4) : Fin 4 :=
  ⟨(rep4Table p.1 i).val ^^^ p.2.val, Nat.xor_lt_two_pow (n := 2) (rep4Table p.1 i).isLt p.2.isLt⟩
private def perm4InvFun (p : Fin 6 × Fin 4) (i : Fin 4) : Fin 4 :=
  ((List.finRange 4).find? fun j ↦ perm4Fun p j == i).getD 0
private def cosetCode4 (a b c : Fin 4) : Fin 6 :=
  let x := b.val ^^^ a.val; let y := c.val ^^^ a.val
  if x == 1 then (if y == 2 then 0 else 3)
  else if x == 2 then (if y == 3 then 1 else 5) else (if y == 1 then 2 else 4)
private def perm4Equiv : (Fin 6 × Fin 4) ≃ Equiv.Perm (Fin 4) where
  toFun p :=
    { toFun := perm4Fun p, invFun := perm4InvFun p
      left_inv := (by decide : ∀ (p : Fin 6 × Fin 4) (i : Fin 4),
        perm4InvFun p (perm4Fun p i) = i) p
      right_inv := (by decide : ∀ (p : Fin 6 × Fin 4) (i : Fin 4),
        perm4Fun p (perm4InvFun p i) = i) p }
  invFun σ := (cosetCode4 (σ 0) (σ 1) (σ 2), σ 0)
  left_inv := (by decide : ∀ p : Fin 6 × Fin 4,
    (cosetCode4 (perm4Fun p 0) (perm4Fun p 1) (perm4Fun p 2), perm4Fun p 0) = p)
  right_inv σ := by
    ext i; let ne {j k : Fin 4} (h : j ≠ k) := σ.injective.ne h
    have h := (by decide : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∀ i : Fin 4, perm4Fun (cosetCode4 a b c, a) i = ![a, b, c, d] i) (σ 0) (σ 1) (σ 2) (σ 3)
      (ne (by decide)) (ne (by decide)) (ne (by decide))
      (ne (by decide)) (ne (by decide)) (ne (by decide)) i
    change (perm4Fun (cosetCode4 (σ 0) (σ 1) (σ 2), σ 0) i).val = (σ i).val
    rw [h]; fin_cases i <;> rfl
private lemma perm4Equiv_zero_zero : perm4Equiv (0, 0) = 1 := by
  ext i; exact congrArg Fin.val ((by decide : ∀ i : Fin 4, perm4Fun (0, 0) i = i) i)
private def invDistCode (p q : Fin 6 × Fin 4) : ℕ :=
  ((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun ij ↦
    ij.1 < ij.2 ∧ perm4InvFun p (perm4Fun q ij.2) < perm4InvFun p (perm4Fun q ij.1)).card
private lemma permInvDist_perm4Equiv (p q : Fin 6 × Fin 4) :
    permInvDist (perm4Equiv p) (perm4Equiv q) = invDistCode p q := by
  rw [permInvDist_def, Finset.inversions_univ]; rfl
private lemma sign_perm4Equiv (p : Fin 6 × Fin 4) :
    Equiv.Perm.sign (perm4Equiv p) = if p.1.val < 3 then 1 else -1 := by revert p; decide
private lemma xorPerm2_mul_perm4Equiv (u : Fin 4) (p : Fin 6 × Fin 4) :
    xorPerm (n := 2) u * perm4Equiv p =
      perm4Equiv (p.1, ⟨p.2.val ^^^ u.val, Nat.xor_lt_two_pow (n := 2) p.2.isLt u.isLt⟩) := by
  ext i; change ((xorPerm (n := 2) u) (perm4Fun p i)).val = _
  rw [xorPerm_apply_val]; exact Nat.xor_assoc (rep4Table p.1 i).val p.2.val u.val
private lemma mem_ranaSubgroup2_perm4Equiv (p : Fin 6 × Fin 4) :
    perm4Equiv p ∈ ranaSubgroup 2 ↔ p.1 = 0 := by
  rw [mem_ranaSubgroup_iff (n := 2)]
  have hx : ∀ v : Fin 4, xorPerm (n := 2) v = perm4Equiv (0, v) := fun v ↦ by
    simpa [perm4Equiv_zero_zero] using xorPerm2_mul_perm4Equiv v (0, 0)
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun hp ↦ ⟨p.2, ?_⟩⟩
  · rw [hx] at hv; exact (congrArg Prod.fst (perm4Equiv.injective hv)).symm
  · rw [hx]; congr 1; exact Prod.ext hp.symm rfl
private lemma mem_rightCoset_rana2_perm4Equiv (p q : Fin 6 × Fin 4) :
    perm4Equiv q ∈ rightCosetSet (ranaSubgroup 2) (perm4Equiv p) ↔ q.1 = p.1 := by
  rw [mem_rightCosetSet_iff]; constructor
  · rintro ⟨h, hh, hmul⟩; obtain ⟨u, rfl⟩ := (mem_ranaSubgroup_iff (n := 2) h).mp hh
    rw [xorPerm2_mul_perm4Equiv] at hmul; exact (congrArg Prod.fst (perm4Equiv.injective hmul)).symm
  · intro hfst
    let u : Fin 4 := ⟨p.2.val ^^^ q.2.val, Nat.xor_lt_two_pow (n := 2) p.2.isLt q.2.isLt⟩
    refine ⟨xorPerm (n := 2) u, (mem_ranaSubgroup_iff (n := 2) _).mpr ⟨u, rfl⟩, ?_⟩
    rw [xorPerm2_mul_perm4Equiv]; congr 1
    exact Prod.ext hfst.symm (Fin.ext ((by decide :
      ∀ a b : Fin 4, a.val ^^^ (a.val ^^^ b.val) = b.val) p.2 q.2))

/-! ### 2. First $\mathcal{G}_{(3)}$ Placement: Square Faces ($\mathcal{G}_{(3)} = 4$) -/

/-- Labeling assigning `σ : Equiv.Perm (Fin 4)` to the 2-element subset `{σ 0, σ 1}`. -/
def squareFaceLabel4 (σ : Equiv.Perm (Fin 4)) : {S : Finset (Fin 4) // S.card = 2} :=
  ⟨{σ 0, σ 1}, Finset.card_pair (fun h ↦ absurd (σ.injective h) (by decide))⟩
lemma squareFaceLabel4_def (σ : Equiv.Perm (Fin 4)) : squareFaceLabel4 σ =
    ⟨{σ 0, σ 1}, Finset.card_pair (fun h ↦ absurd (σ.injective h) (by decide))⟩ := (rfl)
@[simp]
lemma squareFaceLabel4_val (σ : Equiv.Perm (Fin 4)) : (squareFaceLabel4 σ).1 = {σ 0, σ 1} := (rfl)
private lemma squareFace4_pair (a b : Fin 4) : squareFace4 {a, b} =
    Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) ↦ ({σ 0, σ 1} : Finset (Fin 4)) = {a, b}) := by
  ext σ; simp

/-- Each 2-element subset `S` of `Fin 4` determines a 4-vertex square face `squareFace4 S`. -/
theorem squareFace4_card {S : Finset (Fin 4)} (hS : S.card = 2) : (squareFace4 S).card = 4 := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
  rw [squareFace4_pair, filter_univ_eq_map perm4Equiv, Finset.card_map]
  exact (by decide : ∀ a b : Fin 4, a ≠ b → ((Finset.univ : Finset (Fin 6 × Fin 4)).filter
    fun p ↦ ({perm4Fun p 0, perm4Fun p 1} : Finset (Fin 4)) = {a, b}).card = 4) a b hab
/-- Distinct subsets determine disjoint square faces. -/
theorem squareFace4_disjoint {S₁ S₂ : Finset (Fin 4)} (hne : S₁ ≠ S₂) :
    Disjoint (squareFace4 S₁) (squareFace4 S₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne (((mem_squareFace4_iff _ _).mp h₁).symm.trans ((mem_squareFace4_iff _ _).mp h₂))
/-- Six 2-element subsets of `Fin 4` index six square faces partitioning `Equiv.Perm (Fin 4)`. -/
theorem biUnion_squareFace4 : ((Finset.univ : Finset (Fin 4)).powersetCard 2).card = 6 ∧
    ((Finset.univ : Finset (Fin 4)).powersetCard 2).biUnion squareFace4 = Finset.univ := by
  refine ⟨by decide, ?_⟩
  ext σ; simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    mem_squareFace4_iff, Finset.mem_univ, iff_true]
  exact ⟨(squareFaceLabel4 σ).1, (squareFaceLabel4 σ).2, rfl⟩
/-- Permutahedron distances from `v ∈ squareFace4 S` to the 3 other vertices are `{1, 1, 2}`. -/
theorem squareFace4_dist_multiset {S : Finset (Fin 4)} (hS : S.card = 2)
    {v : Equiv.Perm (Fin 4)} (hv : v ∈ squareFace4 S) :
    ((squareFace4 S).erase v).val.map ((permutahedronGraph 4).dist v) =
      ({1, 1, 2} : Multiset ℕ) := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS; obtain ⟨p, rfl⟩ := perm4Equiv.surjective v
  have hdist := funext (permutahedronGraph_dist_eq_permInvDist (perm4Equiv p))
  rw [squareFace4_pair, hdist, map_erase_filter_equiv perm4Equiv _ p]
  simp only [permInvDist_perm4Equiv]
  exact (by decide : ∀ (a b : Fin 4), a ≠ b → ∀ p : Fin 6 × Fin 4,
    ({perm4Fun p 0, perm4Fun p 1} : Finset (Fin 4)) = {a, b} →
    (((Finset.univ : Finset (Fin 6 × Fin 4)).filter
      (fun q ↦ ({perm4Fun q 0, perm4Fun q 1} : Finset (Fin 4)) = {a, b})).erase p).val.map
        (invDistCode p) = ({1, 1, 2} : Multiset ℕ)) a b hab p ((mem_squareFace4_iff _ _).mp hv)
/-- The square-face placement has color-independent constant $\mathcal{G}_{(3)} = 1 + 1 + 2 = 4$. -/
theorem squareFaceLabel4_hasConstantG3 :
    HasConstantG3 (permutahedronGraph 4) squareFaceLabel4 4 := by
  rw [hasConstantG3_iff]; intro v; obtain ⟨p, rfl⟩ := perm4Equiv.surjective v
  rw [g3Sum_permutahedronGraph_eq_intraCorrelator, intraCorrelator_def, sum_filter_equiv perm4Equiv]
  simp only [Subtype.ext_iff, squareFaceLabel4_val, permInvDist_perm4Equiv]
  exact (by decide : ∀ p : Fin 6 × Fin 4, ∑ q ∈ (Finset.univ : Finset (Fin 6 × Fin 4)).filter
    (fun q ↦ ({perm4Fun q 0, perm4Fun q 1} : Finset (Fin 4)) = {perm4Fun p 0, perm4Fun p 1}),
      invDistCode p q = 4) p
/-- The square-face placement is not a proper vertex coloring of `permutahedronGraph 4`. -/
theorem exists_adj_squareFaceLabel4_eq : ∃ σ τ : Equiv.Perm (Fin 4),
    (permutahedronGraph 4).Adj σ τ ∧ squareFaceLabel4 σ = squareFaceLabel4 τ :=
  ⟨1, adjacentSwap 0, (permutahedronGraph_adj _ _).mpr ⟨0, by simp⟩,
    Subtype.ext (by simp only [squareFaceLabel4_val, adjacentSwap_def]; decide)⟩
/-- No proper coloring of `permutahedronGraph 4` has underlying map `squareFaceLabel4`. -/
theorem not_exists_coloring_eq_squareFaceLabel4 :
    ¬ ∃ col : (permutahedronGraph 4).Coloring {S : Finset (Fin 4) // S.card = 2},
      (col : Equiv.Perm (Fin 4) → {S : Finset (Fin 4) // S.card = 2}) = squareFaceLabel4 := by
  rintro ⟨col, hcol⟩; obtain ⟨σ, τ, hadj, heq⟩ := exists_adj_squareFaceLabel4_eq
  exact col.valid hadj (hcol ▸ heq)

/-! ### 3. Supermultiplet Quartets (`ranaSubgroup 2` Cosets) and $\mathcal{G}_{(3)} = 12$ -/

/-- Scoped decidability instance for membership in `ranaSubgroup 2`. -/
scoped instance instDecidablePredMemRana2 :
    DecidablePred (fun σ : Equiv.Perm (Fin 4) ↦ σ ∈ ranaSubgroup 2) :=
  instDecidablePredMemRanaSubgroup 2
/-- Adjacent vertices in `permutahedronGraph d` have opposite permutation parity. -/
theorem sign_ne_of_permutahedronGraph_adj {d : ℕ} {σ τ : Equiv.Perm (Fin d)}
    (hadj : (permutahedronGraph d).Adj σ τ) : Equiv.Perm.sign σ ≠ Equiv.Perm.sign τ := by
  obtain ⟨i, rfl⟩ := (permutahedronGraph_adj σ τ).mp hadj; rw [map_mul, adjacentSwap_sign]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> decide
/-- Every element of `ranaSubgroup 2` is an even permutation. -/
theorem sign_eq_one_of_mem_ranaSubgroup2 {h : Equiv.Perm (Fin 4)} (hh : h ∈ ranaSubgroup 2) :
    Equiv.Perm.sign h = 1 := by
  obtain ⟨p, rfl⟩ := perm4Equiv.surjective h
  rw [sign_perm4Equiv, (mem_ranaSubgroup2_perm4Equiv p).mp hh]; decide
/-- Every non-identity element of `ranaSubgroup 2` has weak Bruhat length at least `2`. -/
theorem two_le_permInvDist_of_mem_ranaSubgroup2 {h : Equiv.Perm (Fin 4)}
    (hh : h ∈ ranaSubgroup 2) (hne : h ≠ 1) : 2 ≤ permInvDist 1 h := by
  obtain ⟨p, rfl⟩ := perm4Equiv.surjective h; rw [← perm4Equiv_zero_zero, permInvDist_perm4Equiv]
  exact (by decide : ∀ p : Fin 6 × Fin 4, p.1 = 0 → p ≠ (0, 0) → 2 ≤ invDistCode (0, 0) p) p
    ((mem_ranaSubgroup2_perm4Equiv p).mp hh) (fun hp ↦ hne (hp ▸ perm4Equiv_zero_zero))
/-- No edge of `permutahedronGraph 4` connects vertices in the same `ranaSubgroup 2` right coset. -/
theorem not_permutahedronGraph_adj_of_mem_rightCoset_rana2 {g σ τ : Equiv.Perm (Fin 4)}
    (hσ : σ ∈ rightCosetSet (ranaSubgroup 2) g) (hτ : τ ∈ rightCosetSet (ranaSubgroup 2) g) :
    ¬ (permutahedronGraph 4).Adj σ τ := by
  obtain ⟨h₁, hh₁, rfl⟩ := (mem_rightCosetSet_iff (ranaSubgroup 2) g σ).mp hσ
  obtain ⟨h₂, hh₂, rfl⟩ := (mem_rightCosetSet_iff (ranaSubgroup 2) g τ).mp hτ
  intro hadj; apply sign_ne_of_permutahedronGraph_adj hadj
  rw [map_mul, map_mul, sign_eq_one_of_mem_ranaSubgroup2 hh₁, sign_eq_one_of_mem_ranaSubgroup2 hh₂]

/-- Canonical 0-fixing coset representatives of the six unsigned supermultiplet quartets. -/
def quartetRep4 : Fin 6 → Equiv.Perm (Fin 4)
  | 0 => mkPerm4 ![0, 1, 2, 3] (by decide) | 1 => mkPerm4 ![0, 2, 3, 1] (by decide)
  | 2 => mkPerm4 ![0, 3, 1, 2] (by decide) | 3 => mkPerm4 ![0, 1, 3, 2] (by decide)
  | 4 => mkPerm4 ![0, 3, 2, 1] (by decide) | 5 => mkPerm4 ![0, 2, 1, 3] (by decide)
/-- The six unsigned 4D $\mathcal{N}=1$ supermultiplet quartets in `Equiv.Perm (Fin 4)`. -/
def quartetSet4 (c : Fin 6) : Finset (Equiv.Perm (Fin 4)) :=
  @rightCosetSet _ _ _ _ (ranaSubgroup 2) (instDecidablePredMemRanaSubgroup 2) (quartetRep4 c)
lemma quartetSet4_def (c : Fin 6) : quartetSet4 c =
    @rightCosetSet _ _ _ _ (ranaSubgroup 2) (instDecidablePredMemRanaSubgroup 2)
      (quartetRep4 c) := (rfl)
private lemma mem_quartetSet4_perm4Equiv (p : Fin 6 × Fin 4) (c : Fin 6) :
    perm4Equiv p ∈ quartetSet4 c ↔ p.1 = c := by
  have hrep : quartetRep4 c = perm4Equiv (c, 0) := by
    fin_cases c <;> ext i <;> fin_cases i <;> (simp only [quartetRep4, mkPerm4_apply]; decide)
  rw [quartetSet4_def, hrep]; exact mem_rightCoset_rana2_perm4Equiv (c, 0) p
private lemma cosetCode4_perm4Equiv (p : Fin 6 × Fin 4) :
    cosetCode4 (perm4Equiv p 0) (perm4Equiv p 1) (perm4Equiv p 2) = p.1 :=
  congrArg Prod.fst (perm4Equiv.symm_apply_apply p)

/-- Proper `Fin 6` vertex coloring of `permutahedronGraph 4` by `ranaSubgroup 2` cosets. -/
def quartetColoring4 : (permutahedronGraph 4).Coloring (Fin 6) :=
  SimpleGraph.Coloring.mk (fun σ ↦ cosetCode4 (σ 0) (σ 1) (σ 2)) (by
    intro σ τ hadj hcol
    obtain ⟨p, rfl⟩ := perm4Equiv.surjective σ; obtain ⟨q, rfl⟩ := perm4Equiv.surjective τ
    rw [cosetCode4_perm4Equiv, cosetCode4_perm4Equiv] at hcol
    exact not_permutahedronGraph_adj_of_mem_rightCoset_rana2
      ((mem_rightCoset_rana2_perm4Equiv p p).mpr rfl)
      ((mem_rightCoset_rana2_perm4Equiv p q).mpr hcol.symm) hadj)
private lemma quartetColoring4_perm4Equiv (p : Fin 6 × Fin 4) :
    quartetColoring4 (perm4Equiv p) = p.1 := cosetCode4_perm4Equiv p
/-- `quartetColoring4 σ = c` holds if and only if `σ ∈ quartetSet4 c`. -/
@[simp]
theorem quartetColoring4_eq_iff (σ : Equiv.Perm (Fin 4)) (c : Fin 6) :
    quartetColoring4 σ = c ↔ σ ∈ quartetSet4 c := by
  obtain ⟨p, rfl⟩ := perm4Equiv.surjective σ
  rw [quartetColoring4_perm4Equiv, mem_quartetSet4_perm4Equiv]
/-- Each color class of `quartetColoring4` is the corresponding `quartetSet4 c`. -/
theorem filter_quartetColoring4_eq (c : Fin 6) :
    (Finset.univ.filter fun w ↦ quartetColoring4 w = c) = quartetSet4 c := by ext w; simp
/-- Every `quartetSet4 c` is a right coset of `ranaSubgroup 2` of cardinality `4`. -/
theorem quartetSet4_card_and_isCoset (c : Fin 6) : (quartetSet4 c).card = 4 ∧
    ∃ g : Equiv.Perm (Fin 4), quartetSet4 c = rightCosetSet (ranaSubgroup 2) g := by
  refine ⟨?_, quartetRep4 c, (rfl)⟩
  rw [← filter_quartetColoring4_eq, filter_univ_eq_map perm4Equiv, Finset.card_map]
  simp only [quartetColoring4_perm4Equiv]
  exact (by decide : ∀ c : Fin 6,
    ((Finset.univ : Finset (Fin 6 × Fin 4)).filter fun p ↦ p.1 = c).card = 4) c
/-- Intra-color-class permutahedron distances of `quartetColoring4` form `{2, 4, 6}`. -/
theorem quartetColoring4_dist_multiset (v : Equiv.Perm (Fin 4)) :
    ((Finset.univ.filter fun w ↦ quartetColoring4 w = quartetColoring4 v).erase v).val.map
      ((permutahedronGraph 4).dist v) = ({2, 4, 6} : Multiset ℕ) := by
  obtain ⟨p, rfl⟩ := perm4Equiv.surjective v
  have hdist := funext (permutahedronGraph_dist_eq_permInvDist (perm4Equiv p))
  rw [hdist, map_erase_filter_equiv perm4Equiv _ p]
  simp only [quartetColoring4_perm4Equiv, permInvDist_perm4Equiv]
  exact (by decide : ∀ p : Fin 6 × Fin 4,
    (((Finset.univ : Finset (Fin 6 × Fin 4)).filter (fun q ↦ q.1 = p.1)).erase p).val.map
      (invDistCode p) = ({2, 4, 6} : Multiset ℕ)) p
/-- The three non-identity elements of `ranaSubgroup 2` have Bruhat lengths `{2, 4, 6}`. -/
theorem ranaSubgroup2_erase_one_dist_multiset :
    (((Finset.univ : Finset (Equiv.Perm (Fin 4))).filter (· ∈ ranaSubgroup 2)).erase 1).val.map
      (permInvDist 1) = ({2, 4, 6} : Multiset ℕ) := by
  refine (congrArg₂ Multiset.map
    (funext fun w ↦ (permutahedronGraph_dist_eq_permInvDist 1 w).symm)
    (congrArg Finset.val (congrArg (Finset.erase · 1) ?_))).trans
      (quartetColoring4_dist_multiset 1)
  ext w; obtain ⟨p, rfl⟩ := perm4Equiv.surjective w; rw [← perm4Equiv_zero_zero]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, quartetColoring4_perm4Equiv]
  exact mem_ranaSubgroup2_perm4Equiv p
/-- `quartetColoring4` is a restricted coloring with magic number $\mathcal{G}_{(3)} = 12$. -/
theorem quartetColoring4_isRestrictedColoring :
    IsRestrictedColoring (permutahedronGraph 4) quartetColoring4 12 := by
  rw [isRestrictedColoring_iff]
  refine ⟨fun c ↦ ⟨perm4Equiv (c, 0), quartetColoring4_perm4Equiv (c, 0)⟩, ?_⟩
  rw [hasConstantG3_iff]; intro v; obtain ⟨p, rfl⟩ := perm4Equiv.surjective v
  rw [g3Sum_permutahedronGraph_eq_intraCorrelator, intraCorrelator_def, sum_filter_equiv perm4Equiv]
  simp only [quartetColoring4_perm4Equiv, permInvDist_perm4Equiv]
  exact (by decide : ∀ p : Fin 6 × Fin 4,
    ∑ q ∈ (Finset.univ : Finset (Fin 6 × Fin 4)).filter (fun q ↦ q.1 = p.1),
      invDistCode p q = 12) p

private def pairs4 : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun ij ↦ ij.1 < ij.2
private lemma permInvDist_eq_card_disagree4 (u w : Equiv.Perm (Fin 4)) : permInvDist u w =
    (pairs4.filter fun ij ↦ decide (u⁻¹ ij.1 < u⁻¹ ij.2) ≠ decide (w⁻¹ ij.1 < w⁻¹ ij.2)).card := by
  obtain ⟨p, rfl⟩ := perm4Equiv.surjective u; obtain ⟨q, rfl⟩ := perm4Equiv.surjective w
  rw [permInvDist_perm4Equiv]; revert p q; decide
private lemma sum_bool_disagree_le {α : Type*} (C : Finset α) (f : α → Bool) (hC : C.card ≤ 4) :
    ∑ u ∈ C, ∑ w ∈ C, (if f u ≠ f w then (1 : ℕ) else 0) ≤ 2 * C.card := by
  let A := ∑ u ∈ C, if f u = true then (1 : ℕ) else 0
  let B := ∑ u ∈ C, if f u = false then (1 : ℕ) else 0
  have hAB : A + B = C.card := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ ↦ 1) fun u _ ↦ by
      cases f u <;> rfl, Finset.sum_const, smul_eq_mul, mul_one]
  have hprod : (∑ u ∈ C, ∑ w ∈ C, if f u ≠ f w then (1 : ℕ) else 0) = A * B + B * A := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ by cases f u <;> cases f w <;> rfl
  rw [hprod, ← hAB]; have hA : A ≤ 4 := by omega
  interval_cases A <;> omega
private lemma sum_g3Sum_permutahedronGraph4_le_twelve_mul_card
    (C : Finset (Equiv.Perm (Fin 4))) (hC : C.card ≤ 4) :
    ∑ u ∈ C, g3Sum (permutahedronGraph 4) C u ≤ 12 * C.card := by
  have hPcard : pairs4.card = 6 := by decide
  have hrewrite : (∑ u ∈ C, g3Sum (permutahedronGraph 4) C u) = ∑ q ∈ pairs4, ∑ u ∈ C, ∑ w ∈ C,
      (if decide (u⁻¹ q.1 < u⁻¹ q.2) ≠ decide (w⁻¹ q.1 < w⁻¹ q.2) then (1 : ℕ) else 0) := by
    simp_rw [g3Sum_permutahedronGraph_eq_intraCorrelator, intraCorrelator_def,
      permInvDist_eq_card_disagree4, Finset.card_filter]
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [hrewrite]
  exact (Finset.sum_le_sum fun q _ ↦
    sum_bool_disagree_le C (fun u ↦ decide (u⁻¹ q.1 < u⁻¹ q.2)) hC).trans (by simp [hPcard]; omega)

/-- For every 4-element subset `C` of `permutahedronGraph 4`, the distance sum is at most `48`. -/
theorem sum_g3Sum_permutahedronGraph4_le (C : Finset (Equiv.Perm (Fin 4))) (hC : C.card = 4) :
    ∑ u ∈ C, g3Sum (permutahedronGraph 4) C u ≤ 48 := by
  have h := sum_g3Sum_permutahedronGraph4_le_twelve_mul_card C (by omega); omega
/-- Sharp upper bound: any 4-element subset with constant $\mathcal{G}_{(3)}$ has `val ≤ 12`. -/
theorem g3_le_twelve_of_card_four {C : Finset (Equiv.Perm (Fin 4))} {val : ℕ}
    (hC : C.card = 4) (hconst : ∀ u ∈ C, g3Sum (permutahedronGraph 4) C u = val) : val ≤ 12 := by
  have hle := sum_g3Sum_permutahedronGraph4_le C hC
  have hsum : ∑ u ∈ C, g3Sum (permutahedronGraph 4) C u = 4 * val := by
    rw [Finset.sum_congr rfl (fun u hu ↦ hconst u hu), Finset.sum_const, hC, smul_eq_mul]
  omega
/-- Every restricted `Fin 6`-coloring of `permutahedronGraph 4` has $\mathcal{G}_{(3)} \le 12$. -/
theorem g3_le_twelve_of_isRestrictedColoring_fin6
    {col : (permutahedronGraph 4).Coloring (Fin 6)} {val : ℕ}
    (hrest : IsRestrictedColoring (permutahedronGraph 4) col val) : val ≤ 12 := by
  obtain ⟨hsurj, hconst⟩ := (isRestrictedColoring_iff _ _ _).mp hrest
  rw [hasConstantG3_iff] at hconst
  let B (c : Fin 6) := Finset.univ.filter fun w ↦ col w = c
  have hcards : ∑ c : Fin 6, (B c).card = 24 := by
    simpa [B, permutahedronGraph4_counts.1] using (Finset.card_eq_sum_card_fiberwise
      (f := (col : _ → Fin 6)) (s := .univ) (t := .univ) fun _ _ ↦ Finset.mem_univ _).symm
  obtain ⟨c, hc⟩ : ∃ c : Fin 6, (B c).card ≤ 4 := by
    by_contra! h; have hge : ∑ _ : Fin 6, 5 ≤ ∑ c : Fin 6, (B c).card :=
      Finset.sum_le_sum fun c _ ↦ h c
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hge; omega
  obtain ⟨v₀, hv₀⟩ := hsurj c
  have hpos : 0 < (B c).card := Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨by simp, hv₀⟩⟩
  have hle := sum_g3Sum_permutahedronGraph4_le_twelve_mul_card (B c) hc
  have hB (u) (hu : u ∈ B c) : g3Sum (permutahedronGraph 4) (B c) u = val := by
    have hbl : B c = Finset.univ.filter fun w ↦ col w = col u := by
      ext w; simp [B, (Finset.mem_filter.mp hu).2]
    rw [hbl]; exact hconst u
  rw [Finset.sum_congr rfl hB, Finset.sum_const, smul_eq_mul] at hle
  exact Nat.le_of_mul_le_mul_left (hle.trans_eq (Nat.mul_comm 12 _)) hpos

/-! ### 4. Restricted Chromatic Number `2` of the Order-4 Permutahedron -/

private lemma colorable_of_restrictedColorable {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} (h : RestrictedColorable G n) : G.Colorable n := by
  obtain ⟨col, _, _⟩ := (restrictedColorable_iff G n).mp h; simpa using col.colorable
private lemma restrictedChromaticNumber_le_of_restrictedColorable {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n : ℕ} (h : RestrictedColorable G n) :
    restrictedChromaticNumber G ≤ (n : ℕ∞) := by
  rw [restrictedChromaticNumber_def]; exact biInf_le (fun m : ℕ ↦ (m : ℕ∞)) h
/-- Ordinary chromatic number is bounded above by restricted chromatic number. -/
theorem chromaticNumber_le_restrictedChromaticNumber {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.chromaticNumber ≤ restrictedChromaticNumber G := by
  rw [restrictedChromaticNumber_def]
  exact le_iInf₂ fun _ hn ↦ (colorable_of_restrictedColorable hn).chromaticNumber_le

/-- Proper bipartite `Fin 2`-coloring of `permutahedronGraph 4` (`0` = even/gold, `1` = odd). -/
def parityColoring4 : (permutahedronGraph 4).Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk (fun σ ↦ if Equiv.Perm.sign σ = 1 then 0 else 1) (by
    intro σ τ hadj heq; apply sign_ne_of_permutahedronGraph_adj hadj
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hτ | hτ <;> simp [hσ, hτ] at heq ⊢)
@[simp]
lemma parityColoring4_apply (σ : Equiv.Perm (Fin 4)) :
    parityColoring4 σ = (if Equiv.Perm.sign σ = 1 then 0 else 1) := (rfl)
/-- `parityColoring4` is a restricted coloring with $\mathcal{G}_{(3)} = 36$. -/
theorem parityColoring4_isRestrictedColoring :
    IsRestrictedColoring (permutahedronGraph 4) parityColoring4 36 := by
  rw [isRestrictedColoring_iff]; refine ⟨fun c ↦ ?_, ?_⟩
  · fin_cases c
    · exact ⟨1, by simp⟩
    · exact ⟨adjacentSwap 0, by simp [adjacentSwap_sign]⟩
  · rw [hasConstantG3_iff]; intro v; obtain ⟨p, rfl⟩ := perm4Equiv.surjective v
    have hpar (q : Fin 6 × Fin 4) :
        parityColoring4 (perm4Equiv q) = (if q.1.val < 3 then 0 else 1) := by
      rw [parityColoring4_apply]; revert q; decide
    rw [g3Sum_permutahedronGraph_eq_intraCorrelator, intraCorrelator_def,
      sum_filter_equiv perm4Equiv]
    simp only [hpar, permInvDist_perm4Equiv]
    exact (by decide : ∀ p : Fin 6 × Fin 4, ∑ q ∈ (Finset.univ : Finset (Fin 6 × Fin 4)).filter
      (fun q ↦ (if q.1.val < 3 then (0 : Fin 2) else 1) =
        (if p.1.val < 3 then (0 : Fin 2) else 1)), invDistCode p q = 36) p

/-- The chromatic number of `permutahedronGraph 4` is `2`. -/
theorem permutahedronGraph4_chromaticNumber : (permutahedronGraph 4).chromaticNumber = 2 := by
  have hrc : RestrictedColorable (permutahedronGraph 4) 2 :=
    (restrictedColorable_iff _ _).mpr ⟨parityColoring4, 36, parityColoring4_isRestrictedColoring⟩
  exact le_antisymm (colorable_of_restrictedColorable hrc).chromaticNumber_le
    (SimpleGraph.two_le_chromaticNumber_of_adj
      ((permutahedronGraph_adj 1 (adjacentSwap 0)).mpr ⟨0, by simp⟩))
/-- `permutahedronGraph 4` is neither `0`- nor `1`-restrictedly colorable. -/
theorem permutahedronGraph4_not_restrictedColorable_zero_one :
    ¬ RestrictedColorable (permutahedronGraph 4) 0 ∧
      ¬ RestrictedColorable (permutahedronGraph 4) 1 := by
  have h2 := permutahedronGraph4_chromaticNumber
  exact ⟨fun h0 ↦ absurd (h2 ▸ (colorable_of_restrictedColorable h0).chromaticNumber_le)
      (by decide),
    fun h1 ↦ absurd (h2 ▸ (colorable_of_restrictedColorable h1).chromaticNumber_le) (by decide)⟩
/-- The restricted chromatic number of `permutahedronGraph 4` is `2`. -/
theorem permutahedronGraph4_restrictedChromaticNumber :
    restrictedChromaticNumber (permutahedronGraph 4) = 2 := by
  have hrc : RestrictedColorable (permutahedronGraph 4) 2 :=
    (restrictedColorable_iff _ _).mpr ⟨parityColoring4, 36, parityColoring4_isRestrictedColoring⟩
  exact le_antisymm (restrictedChromaticNumber_le_of_restrictedColorable hrc)
    (permutahedronGraph4_chromaticNumber ▸
      chromaticNumber_le_restrictedChromaticNumber (permutahedronGraph 4))

/-! ### 5. Rectified Cuboctahedron Graph, Restricted Chromatic Number `3`, and $2 \times 3 = 6$ -/

private def alt4Equiv : (Fin 3 × Fin 4) ≃ alternatingGroup (Fin 4) where
  toFun p := ⟨perm4Equiv (⟨p.1.val, by omega⟩, p.2), by
    rw [Equiv.Perm.mem_alternatingGroup, sign_perm4Equiv]; simp [p.1.isLt]⟩
  invFun u := ⟨⟨(perm4Equiv.symm u.1).1.val, by
    have hu := Equiv.Perm.mem_alternatingGroup.mp u.2
    rw [← perm4Equiv.apply_symm_apply u.1, sign_perm4Equiv] at hu
    by_contra hge; simp [hge] at hu⟩, (perm4Equiv.symm u.1).2⟩
  left_inv p := by ext <;> simp
  right_inv u := Subtype.ext (by simp)
private def cuboctAdjCode (p q : Fin 3 × Fin 4) : Bool :=
  let f := fun i : Fin 4 ↦ perm4InvFun (⟨p.1.val, by omega⟩, p.2)
    (perm4Fun (⟨q.1.val, by omega⟩, q.2) i)
  decide ((cosetCode4 (f 0) (f 1) (f 2), f 0) ∈
    ({(2, 1), (1, 2), (1, 0), (2, 0)} : Finset (Fin 6 × Fin 4)))
private lemma cuboctahedronGraph_adj_alt4Equiv (p q : Fin 3 × Fin 4) :
    cuboctahedronGraph.Adj (alt4Equiv p) (alt4Equiv q) ↔ cuboctAdjCode p q = true := by
  have hstep (a b : Fin 3) (r : Fin 6 × Fin 4)
      (hr : ∀ i : Fin 4, (adjacentSwap (d := 4) a * adjacentSwap (d := 4) b) i = perm4Fun r i) :
      adjacentSwap (d := 4) a * adjacentSwap (d := 4) b = perm4Equiv r := by
    ext i; exact congrArg Fin.val (hr i)
  have hsteps : cuboctahedronSteps =
      ({(2, 1), (1, 2), (1, 0), (2, 0)} : Finset (Fin 6 × Fin 4)).map perm4Equiv.toEmbedding := by
    rw [cuboctahedronSteps_def, hstep 0 1 (2, 1) (by simp only [adjacentSwap_def]; decide),
      hstep 1 0 (1, 2) (by simp only [adjacentSwap_def]; decide),
      hstep 1 2 (1, 0) (by simp only [adjacentSwap_def]; decide),
      hstep 2 1 (2, 0) (by simp only [adjacentSwap_def]; decide)]
    ext σ; simp [Finset.mem_insert, Finset.mem_singleton]
  rw [cuboctahedronGraph_adj, hsteps, Finset.mem_map_equiv]
  unfold cuboctAdjCode; simp only [decide_eq_true_eq]; rfl

/-- The alternating group `alternatingGroup (Fin 4)` has cardinality `12`. -/
theorem card_alternatingGroup_fin4 : Fintype.card (alternatingGroup (Fin 4)) = 12 := by
  have h := two_mul_card_alternatingGroup (α := Fin 4)
  rw [permutahedronGraph4_counts.1] at h; omega
/-- Every vertex of `cuboctahedronGraph` has degree `4`. -/
theorem cuboctahedronGraph_degree (u : alternatingGroup (Fin 4)) :
    cuboctahedronGraph.degree u = 4 := by
  obtain ⟨p, rfl⟩ := alt4Equiv.surjective u
  have hnbhd : cuboctahedronGraph.neighborFinset (alt4Equiv p) =
      Finset.univ.filter (fun v ↦ cuboctahedronGraph.Adj (alt4Equiv p) v) := by
    ext v; simp [SimpleGraph.mem_neighborFinset]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbhd, filter_univ_eq_map alt4Equiv,
    Finset.card_map]; simp only [cuboctahedronGraph_adj_alt4Equiv]
  exact (by decide : ∀ p : Fin 3 × Fin 4,
    ((Finset.univ : Finset (Fin 3 × Fin 4)).filter fun q ↦ cuboctAdjCode p q = true).card = 4) p
/-- `cuboctahedronGraph` is 4-regular and has `24` edges. -/
theorem cuboctahedronGraph_card_edgeFinset :
    cuboctahedronGraph.IsRegularOfDegree 4 ∧ cuboctahedronGraph.edgeFinset.card = 24 := by
  refine ⟨cuboctahedronGraph_degree, ?_⟩
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges cuboctahedronGraph
  simp only [cuboctahedronGraph_degree, Finset.sum_const, Finset.card_univ,
    card_alternatingGroup_fin4, smul_eq_mul] at hsum; omega
/-- `cuboctahedronGraph` contains a triangle (`3`-clique), so its chromatic number is $\ge 3$. -/
theorem cuboctahedronGraph_has_triangle :
    (∃ f : Fin 3 → alternatingGroup (Fin 4),
      Pairwise fun i j ↦ cuboctahedronGraph.Adj (f i) (f j)) ∧
    (3 : ℕ∞) ≤ cuboctahedronGraph.chromaticNumber := by
  let g : Fin 3 → Fin 3 × Fin 4 := ![(0, 0), (2, 1), (1, 2)]
  have htri : Pairwise fun i j ↦ cuboctahedronGraph.Adj (alt4Equiv (g i)) (alt4Equiv (g j)) := by
    intro i j hij; rw [cuboctahedronGraph_adj_alt4Equiv]
    exact (by decide : ∀ i j : Fin 3, i ≠ j → cuboctAdjCode (g i) (g j) = true) i j hij
  exact ⟨⟨fun i ↦ alt4Equiv (g i), htri⟩,
    SimpleGraph.le_chromaticNumber_of_pairwise_adj (by simp) _ htri⟩
/-- `cuboctahedronGraph` is not 2-colorable, nor restrictedly `n`-colorable for `n ≤ 2`. -/
theorem cuboctahedronGraph_not_colorable_two :
    ¬ cuboctahedronGraph.Colorable 2 ∧ ¬ RestrictedColorable cuboctahedronGraph 0 ∧
      ¬ RestrictedColorable cuboctahedronGraph 1 ∧ ¬ RestrictedColorable cuboctahedronGraph 2 := by
  have hnot2 : ¬ cuboctahedronGraph.Colorable 2 := fun hc ↦
    absurd (cuboctahedronGraph_has_triangle.2.trans hc.chromaticNumber_le) (by decide)
  exact ⟨hnot2, fun h0 ↦ hnot2 ((colorable_of_restrictedColorable h0).mono (by omega)),
    fun h1 ↦ hnot2 ((colorable_of_restrictedColorable h1).mono (by omega)),
    fun h2 ↦ hnot2 (colorable_of_restrictedColorable h2)⟩

private def cuboctDistCode (p q : Fin 3 × Fin 4) : ℕ :=
  if p = q then 0 else if cuboctAdjCode p q = true then 1
  else if ∃ r : Fin 3 × Fin 4, cuboctAdjCode p r = true ∧ cuboctAdjCode r q = true then 2 else 3
private lemma three_le_walk_length {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (h2 : ¬ ∃ m, G.Adj u m ∧ G.Adj m v) :
    ∀ w : G.Walk u v, 3 ≤ w.length
  | .nil => absurd rfl hne
  | .cons ha .nil => absurd ha hnadj
  | .cons ha (.cons hb .nil) => absurd ⟨_, ha, hb⟩ h2
  | .cons _ (.cons _ (.cons _ _)) => by simp only [SimpleGraph.Walk.length_cons]; omega
private lemma cuboctahedronGraph_dist_alt4Equiv (p q : Fin 3 × Fin 4) :
    cuboctahedronGraph.dist (alt4Equiv p) (alt4Equiv q) = cuboctDistCode p q := by
  let step {a b : Fin 3 × Fin 4} (h : cuboctAdjCode a b = true) :=
    (cuboctahedronGraph_adj_alt4Equiv a b).mpr h
  let nilq : cuboctahedronGraph.Walk (alt4Equiv q) (alt4Equiv q) := SimpleGraph.Walk.nil
  unfold cuboctDistCode; split_ifs with hpq hadj h2
  · subst hpq; exact SimpleGraph.dist_self
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr (step hadj)
  · obtain ⟨r, hpr, hrq⟩ := h2
    let w := SimpleGraph.Walk.cons (step hpr) (SimpleGraph.Walk.cons (step hrq) nilq)
    have hle : cuboctahedronGraph.dist (alt4Equiv p) (alt4Equiv q) ≤ 2 :=
      (SimpleGraph.dist_le w).trans_eq (by simp [w, nilq])
    have hgt := SimpleGraph.Reachable.one_lt_dist_of_ne_of_not_adj ⟨w⟩
      (fun h ↦ hpq (alt4Equiv.injective h))
      (fun h ↦ hadj ((cuboctahedronGraph_adj_alt4Equiv p q).mp h))
    omega
  · obtain ⟨r₁, r₂, hr1, hr12, hr2⟩ := (by decide : ∀ p q : Fin 3 × Fin 4, p ≠ q →
      cuboctAdjCode p q ≠ true → (∀ r, ¬ (cuboctAdjCode p r = true ∧ cuboctAdjCode r q = true)) →
      ∃ r₁ r₂, cuboctAdjCode p r₁ = true ∧ cuboctAdjCode r₁ r₂ = true ∧
        cuboctAdjCode r₂ q = true) p q hpq hadj (not_exists.mp h2)
    let w := SimpleGraph.Walk.cons (step hr1)
      (SimpleGraph.Walk.cons (step hr12) (SimpleGraph.Walk.cons (step hr2) nilq))
    have hle : cuboctahedronGraph.dist (alt4Equiv p) (alt4Equiv q) ≤ 3 :=
      (SimpleGraph.dist_le w).trans_eq (by simp [w, nilq])
    obtain ⟨w₀, hw₀⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist ⟨w⟩
    have hno2 : ¬ ∃ m, cuboctahedronGraph.Adj (alt4Equiv p) m ∧
        cuboctahedronGraph.Adj m (alt4Equiv q) := fun ⟨m, hm1, hm2⟩ ↦ by
      obtain ⟨r, rfl⟩ := alt4Equiv.surjective m
      exact h2 ⟨r, (cuboctahedronGraph_adj_alt4Equiv p r).mp hm1,
        (cuboctahedronGraph_adj_alt4Equiv r q).mp hm2⟩
    have hge3 := three_le_walk_length (fun h ↦ hpq (alt4Equiv.injective h))
      (fun h ↦ hadj ((cuboctahedronGraph_adj_alt4Equiv p q).mp h)) hno2 w₀
    omega
private lemma quartetColoring4_lt_three {σ : Equiv.Perm (Fin 4)}
    (hσ : σ ∈ alternatingGroup (Fin 4)) : (quartetColoring4 σ).val < 3 := by
  obtain ⟨p, rfl⟩ := perm4Equiv.surjective σ; have hs := Equiv.Perm.mem_alternatingGroup.mp hσ
  rw [sign_perm4Equiv] at hs; rw [quartetColoring4_perm4Equiv]; by_contra hge; simp [hge] at hs

/-- Proper `Fin 3`-coloring of `cuboctahedronGraph` by the `ranaSubgroup 2` cosets in $A_4$. -/
def cuboctahedronColoring : cuboctahedronGraph.Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk (fun u ↦ ⟨(quartetColoring4 u.1).val, quartetColoring4_lt_three u.2⟩)
    (by
      intro u v hadj heq
      obtain ⟨p, rfl⟩ := alt4Equiv.surjective u; obtain ⟨q, rfl⟩ := alt4Equiv.surjective v
      have hpq : p.1 = q.1 := Fin.ext (by
        simpa [alt4Equiv, quartetColoring4_perm4Equiv] using congrArg Fin.val heq)
      exact (by decide : ∀ p q : Fin 3 × Fin 4, cuboctAdjCode p q = true → p.1 ≠ q.1) p q
        ((cuboctahedronGraph_adj_alt4Equiv p q).mp hadj) hpq)
@[simp]
lemma cuboctahedronColoring_val (u : alternatingGroup (Fin 4)) :
    (cuboctahedronColoring u).val = (quartetColoring4 u.1).val := (rfl)
private lemma cuboctahedronColoring_alt4Equiv (p : Fin 3 × Fin 4) :
    cuboctahedronColoring (alt4Equiv p) = p.1 := by
  ext; simp [alt4Equiv, quartetColoring4_perm4Equiv]
/-- The three color classes of `cuboctahedronColoring` map to `quartetSet4 0, 1, 2`. -/
theorem image_filter_cuboctahedronColoring_eq_quartetSet4 (c : Fin 3) :
    ((Finset.univ.filter fun u : alternatingGroup (Fin 4) ↦
      cuboctahedronColoring u = c).image Subtype.val) = quartetSet4 ⟨c.val, by omega⟩ := by
  ext σ; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨p, rfl⟩ := perm4Equiv.surjective σ; rw [mem_quartetSet4_perm4Equiv]; constructor
  · rintro ⟨u, rfl, hu⟩; obtain ⟨q, rfl⟩ := alt4Equiv.surjective u
    rw [cuboctahedronColoring_alt4Equiv]
    exact (congrArg Prod.fst (perm4Equiv.injective hu)).symm
  · intro hp; refine ⟨alt4Equiv (c, p.2), cuboctahedronColoring_alt4Equiv (c, p.2), ?_⟩
    change perm4Equiv (⟨c.val, by omega⟩, p.2) = perm4Equiv p; rw [← hp]
/-- Intra-coset distances on `cuboctahedronGraph` form the multiset `{2, 2, 3}`. -/
theorem cuboctahedronColoring_dist_multiset (u : alternatingGroup (Fin 4)) :
    ((Finset.univ.filter fun w ↦
      cuboctahedronColoring w = cuboctahedronColoring u).erase u).val.map
        (cuboctahedronGraph.dist u) = ({2, 2, 3} : Multiset ℕ) := by
  obtain ⟨p, rfl⟩ := alt4Equiv.surjective u; rw [map_erase_filter_equiv alt4Equiv _ p]
  simp only [cuboctahedronColoring_alt4Equiv, cuboctahedronGraph_dist_alt4Equiv]
  exact (by decide : ∀ p : Fin 3 × Fin 4,
    (((Finset.univ : Finset (Fin 3 × Fin 4)).filter (fun q ↦ q.1 = p.1)).erase p).val.map
      (cuboctDistCode p) = ({2, 2, 3} : Multiset ℕ)) p
/-- `cuboctahedronColoring` is a restricted coloring of `cuboctahedronGraph` with value `7`. -/
theorem cuboctahedronColoring_isRestrictedColoring :
    IsRestrictedColoring cuboctahedronGraph cuboctahedronColoring 7 := by
  rw [isRestrictedColoring_iff]
  refine ⟨fun c ↦ ⟨alt4Equiv (c, 0), cuboctahedronColoring_alt4Equiv (c, 0)⟩, ?_⟩
  rw [hasConstantG3_iff]; intro u; obtain ⟨p, rfl⟩ := alt4Equiv.surjective u
  rw [g3Sum_def, sum_filter_equiv alt4Equiv]
  simp only [cuboctahedronColoring_alt4Equiv, cuboctahedronGraph_dist_alt4Equiv]
  exact (by decide : ∀ p : Fin 3 × Fin 4,
    ∑ q ∈ (Finset.univ : Finset (Fin 3 × Fin 4)).filter (fun q ↦ q.1 = p.1),
      cuboctDistCode p q = 7) p
/-- The chromatic number and restricted chromatic number of `cuboctahedronGraph` are both `3`. -/
theorem cuboctahedronGraph_restrictedChromaticNumber :
    cuboctahedronGraph.chromaticNumber = 3 ∧ restrictedChromaticNumber cuboctahedronGraph = 3 := by
  have hrc : RestrictedColorable cuboctahedronGraph 3 := (restrictedColorable_iff _ _).mpr
    ⟨cuboctahedronColoring, 7, cuboctahedronColoring_isRestrictedColoring⟩
  have hchi : cuboctahedronGraph.chromaticNumber = 3 :=
    le_antisymm (colorable_of_restrictedColorable hrc).chromaticNumber_le
      cuboctahedronGraph_has_triangle.2
  exact ⟨hchi, le_antisymm (restrictedChromaticNumber_le_of_restrictedColorable hrc)
    (hchi ▸ chromaticNumber_le_restrictedChromaticNumber cuboctahedronGraph)⟩

/-- Left-multiplying an odd permutation in `Equiv.Perm (Fin 4)` by `adjacentSwap 0` gives $A_4$. -/
lemma mul_adjacentSwap0_mem_alternatingGroup_of_sign_ne_one {σ : Equiv.Perm (Fin 4)}
    (hσ : Equiv.Perm.sign σ ≠ 1) : adjacentSwap (d := 4) 0 * σ ∈ alternatingGroup (Fin 4) := by
  rw [Equiv.Perm.mem_alternatingGroup, map_mul, adjacentSwap_sign]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
  · exact absurd h1 hσ
  · rw [hm1]; decide
/-- Proper `Fin 6`-coloring of `permutahedronGraph 4` produced by the $2 \times 3 = 6$ recoloring
of metallic gold and silver vertices via `cuboctahedronColoring`. -/
def recoloredPermutahedronColoring4 : (permutahedronGraph 4).Coloring (Fin 6) :=
  SimpleGraph.Coloring.mk (fun σ ↦ finProdFinEquiv
    (parityColoring4 σ,
      if h : Equiv.Perm.sign σ = 1 then
        cuboctahedronColoring ⟨σ, Equiv.Perm.mem_alternatingGroup.mpr h⟩
      else
        cuboctahedronColoring ⟨adjacentSwap (d := 4) 0 * σ,
          mul_adjacentSwap0_mem_alternatingGroup_of_sign_ne_one h⟩)) (by
    intro σ τ hadj heq
    exact parityColoring4.valid hadj (congrArg Prod.fst (finProdFinEquiv.injective heq)))
@[simp]
lemma recoloredPermutahedronColoring4_apply (σ : Equiv.Perm (Fin 4)) :
    recoloredPermutahedronColoring4 σ = finProdFinEquiv
      (parityColoring4 σ,
        if h : Equiv.Perm.sign σ = 1 then
          cuboctahedronColoring ⟨σ, Equiv.Perm.mem_alternatingGroup.mpr h⟩
        else
          cuboctahedronColoring ⟨adjacentSwap (d := 4) 0 * σ,
            mul_adjacentSwap0_mem_alternatingGroup_of_sign_ne_one h⟩) := (rfl)
/-- The $2 \times 3 = 6$ recoloring `recoloredPermutahedronColoring4` equals `quartetColoring4`. -/
theorem recoloredPermutahedronColoring4_eq_quartetColoring4 :
    recoloredPermutahedronColoring4 = quartetColoring4 := by
  ext σ; obtain ⟨p, rfl⟩ := perm4Equiv.surjective σ
  rw [recoloredPermutahedronColoring4_apply, quartetColoring4_perm4Equiv]
  split_ifs with hs
  · simp [parityColoring4_apply, hs, finProdFinEquiv, cuboctahedronColoring_val,
      quartetColoring4_perm4Equiv]
  · have hp : ¬ p.1.val < 3 := fun h ↦ hs (by simp [sign_perm4Equiv, h])
    simp only [parityColoring4_apply, hs, ↓reduceIte, finProdFinEquiv, Equiv.coe_fn_mk,
      Fin.val_one, cuboctahedronColoring_val]
    change (cosetCode4 ((adjacentSwap (d := 4) 0 * perm4Equiv p) 0)
      ((adjacentSwap (d := 4) 0 * perm4Equiv p) 1)
      ((adjacentSwap (d := 4) 0 * perm4Equiv p) 2)).val + 3 * 1 = p.1.val
    simp only [Equiv.Perm.mul_apply, adjacentSwap_def]; revert p hp; decide
/-- `recoloredPermutahedronColoring4` satisfies `IsRestrictedColoring ... 12` with `ranaSubgroup 2`
coset color classes. -/
theorem recoloredPermutahedronColoring4_isRestrictedColoring :
    IsRestrictedColoring (permutahedronGraph 4) recoloredPermutahedronColoring4 12 ∧
      ∀ c : Fin 6, ∃ g : Equiv.Perm (Fin 4),
        (Finset.univ.filter fun w ↦ recoloredPermutahedronColoring4 w = c) =
          rightCosetSet (ranaSubgroup 2) g := by
  rw [recoloredPermutahedronColoring4_eq_quartetColoring4]
  refine ⟨quartetColoring4_isRestrictedColoring, fun c ↦ ?_⟩
  rw [filter_quartetColoring4_eq]; exact (quartetSet4_card_and_isCoset c).2

end Papers.arxiv_2304_09830
