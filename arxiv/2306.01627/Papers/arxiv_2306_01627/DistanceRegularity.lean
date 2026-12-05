module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena V. Konstantinova, Artem Kravchuk,
   "Distinct eigenvalues of the Transposition graph", arXiv:2306.01627v1,
   https://arxiv.org/abs/2306.01627. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistanceRegular
public import PaperLib.Combinatorics.SpectralGraph.CayleySpectrum
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Structural Invariants and Distance-Regularity Dichotomy of the Transposition Graph

This module formalizes the Section 1 structural invariants and distance-regularity /
distance-transitivity dichotomy of the transposition graph
$T_n = \mathrm{Cay}(\mathfrak{S}_n, \{(i\; j) : i \ne j\})$ from Elena V. Konstantinova and
Artem Kravchuk, *Distinct eigenvalues of the Transposition graph*
(`main.tex`, `\label{sec1}`):

1. **Structural invariants**: `isBipartite_transpositionGraph`, `transpositionGraph_structure`,
   and `transpositionGraph_structure_of_two_le` bundle connectedness, bipartiteness
   ($2$-colorability, and non-$1$-colorability for $n \ge 2$), $\binom{n}{2}$-regularity,
   order $n!$, diameter $n - 1$, and edge-transitivity.
2. **Small-$n$ isomorphisms and distance-transitivity/distance-regularity ($n = 2, 3$)**:
   `transpositionGraphTwoIsoTop` ($T_2 \cong K_2$) and
   `transpositionGraphThreeIsoCompleteBipartiteThree` ($T_3 \cong K_{3,3}$) yield
   `isDistanceTransitive_transpositionGraph_two`, `isDistanceRegular_transpositionGraph_two`
   (`completeTwoArray`), `isDistanceTransitive_transpositionGraph_three`, and
   `isDistanceRegular_transpositionGraph_three` (`completeBipartiteThreeArray`), refuting the
   unqualified Section 1 claims for all $n \ge 2$ and all $n \ge 3$
   (`not_forall_two_le_not_isDistanceRegular_transpositionGraph`,
   `not_forall_two_le_not_isDistanceTransitive_transpositionGraph`,
   `not_forall_three_le_not_isDistanceRegular_transpositionGraph`,
   `not_forall_three_le_not_isDistanceTransitive_transpositionGraph`).
3. **Failure of distance-regularity and distance-transitivity for $n \ge 4$**:
   `not_isDistanceRegular_transpositionGraph` and `not_isDistanceTransitive_transpositionGraph`
   show $(0\; 1\; 2)$ and $(0\; 1)(2\; 3)$ lie at distance $2$ from $1$ in $T_n$ with $3$ and $2$
   common neighbors with $1$ respectively, refuting well-definedness of $c_2$.
-/

@[expose] public section

namespace Papers.arxiv_2306_01627

open SimpleGraph

/-! ### 1. Structural Invariants of $T_n$ -/

section Structure

/-- For every $n \in \mathbb{N}$, the transposition graph $T_n$ is bipartite. -/
theorem isBipartite_transpositionGraph (n : ℕ) : (transpositionGraph n).IsBipartite :=
  colorable_two_transpositionGraph n

/-- Unconditional structural summary for the transposition graph $T_n$: for every
$n \in \mathbb{N}$, `transpositionGraph n` is connected, bipartite ($2$-colorable),
$\binom{n}{2}$-regular of order $n!$, has diameter $n - 1$, and is edge-transitive. -/
theorem transpositionGraph_structure (n : ℕ) :
    (transpositionGraph n).Connected ∧
      (transpositionGraph n).IsBipartite ∧
      (transpositionGraph n).Colorable 2 ∧
      (transpositionGraph n).IsRegularOfDegree (n.choose 2) ∧
      Fintype.card (Equiv.Perm (Fin n)) = n.factorial ∧
      (transpositionGraph n).diam = n - 1 ∧
      (transpositionGraph n).IsEdgeTransitive :=
  ⟨connected_transpositionGraph n, isBipartite_transpositionGraph n,
    colorable_two_transpositionGraph n, isRegularOfDegree_transpositionGraph n,
    by simp [Fintype.card_perm], diam_transpositionGraph n,
    isEdgeTransitive_transpositionGraph n⟩

/-- Structural summary for $T_n$ when $n \ge 2$: in addition to connectedness, bipartiteness
($2$-colorability), $\binom{n}{2}$-regularity, order $n!$, diameter $n - 1$, and
edge-transitivity, $T_n$ has at least one edge so it is not $1$-colorable, has positive degree,
and has diameter at least $1$. -/
theorem transpositionGraph_structure_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (transpositionGraph n).Connected ∧
      (transpositionGraph n).IsBipartite ∧
      (transpositionGraph n).Colorable 2 ∧
      ¬ (transpositionGraph n).Colorable 1 ∧
      (transpositionGraph n).IsRegularOfDegree (n.choose 2) ∧
      0 < n.choose 2 ∧
      Fintype.card (Equiv.Perm (Fin n)) = n.factorial ∧
      (transpositionGraph n).diam = n - 1 ∧
      1 ≤ (transpositionGraph n).diam ∧
      (transpositionGraph n).IsEdgeTransitive := by
  obtain ⟨hconn, hbip, hcol2, hreg, hcard, hdiam, het⟩ := transpositionGraph_structure n
  have hncol1 : ¬ (transpositionGraph n).Colorable 1 := by
    rintro ⟨c⟩
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
    have hadj : (transpositionGraph n).Adj 1 (Equiv.swap a b) := by
      rw [transpositionGraph_adj_iff_isSwap, inv_one, mul_one]
      exact ⟨a, b, hab, rfl⟩
    exact c.valid hadj (Subsingleton.elim _ _)
  exact ⟨hconn, hbip, hcol2, hncol1, hreg, Nat.choose_pos hn, hcard, hdiam,
    by rw [hdiam]; omega, het⟩

end Structure

/-! ### 2. Small-$n$ Isomorphisms and Distance-Regularity at $n = 2, 3$ -/

section SmallCases

/-- Intersection array $(1; 1)$ of the complete graph $K_2$ (and $T_2$). -/
def completeTwoArray : IntersectionArray 1 where
  b _ := 1
  c _ := 1

/-- Intersection array $(3, 2; 1, 3)$ of the complete bipartite graph $K_{3,3}$ (and $T_3$). -/
def completeBipartiteThreeArray : IntersectionArray 2 where
  b i := if i.val = 0 then 3 else 2
  c i := if i.val = 0 then 1 else 3

/-- Explicit graph isomorphism $T_2 \cong K_2$ (`⊤ : SimpleGraph (Fin 2)`). -/
def transpositionGraphTwoIsoTop : transpositionGraph 2 ≃g (⊤ : SimpleGraph (Fin 2)) :=
  transpositionGraphTwoIsoPathGraphTwo.trans
    { toEquiv := Equiv.refl (Fin 2)
      map_rel_iff' := fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide }

/-- Positive counterexample at $n = 2$: $T_2 \cong K_2$ is distance-transitive. -/
theorem isDistanceTransitive_transpositionGraph_two :
    (transpositionGraph 2).IsDistanceTransitive :=
  (SimpleGraph.Iso.isDistanceTransitive_iff transpositionGraphTwoIsoTop).mpr
    isDistanceTransitive_top

/-- Positive counterexample at $n = 2$: $T_2 \cong K_2$ is distance-regular of valency $1$,
diameter $1$, and intersection array `completeTwoArray` $(1; 1)$. -/
theorem isDistanceRegular_transpositionGraph_two :
    (transpositionGraph 2).IsDistanceRegular 1 1 completeTwoArray :=
  (SimpleGraph.Iso.isDistanceRegular_iff transpositionGraphTwoIsoTop).mpr
    (by simpa [completeTwoArray] using (isDistanceRegular_top (V := Fin 2)))

private lemma perm_fin_three_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ σ = Equiv.swap 0 2 * Equiv.swap 1 2 ∨
      σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 := by
  revert σ; decide

private lemma transpositionGraph_three_adj_iff_sign_ne (u v : Equiv.Perm (Fin 3)) :
    (transpositionGraph 3).Adj u v ↔ Equiv.Perm.sign u ≠ Equiv.Perm.sign v := by
  constructor
  · intro huv
    have hs := Equiv.Perm.IsSwap.sign_eq ((transpositionGraph_adj_iff_isSwap u v).mp huv)
    rw [map_mul, map_inv, Int.units_inv_eq_self] at hs
    rcases Int.units_eq_one_or (Equiv.Perm.sign u) with hu | hu <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign v) with hv | hv <;> simp_all
  · intro hne
    rw [transpositionGraph_adj_iff_isSwap]
    have hsign : Equiv.Perm.sign (v * u⁻¹) = -1 := by
      rw [map_mul, map_inv, Int.units_inv_eq_self]
      rcases Int.units_eq_one_or (Equiv.Perm.sign u) with hu | hu <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign v) with hv | hv <;> simp_all
    rcases perm_fin_three_cases (v * u⁻¹) with h | h | h | h | h | h
    · simp [h] at hsign
    · rw [h] at hsign; exact absurd hsign (by decide)
    · rw [h] at hsign; exact absurd hsign (by decide)
    · rw [h]; exact ⟨1, 2, by decide, rfl⟩
    · rw [h]; exact ⟨0, 1, by decide, rfl⟩
    · rw [h]; exact ⟨0, 2, by decide, rfl⟩

/-- Explicit graph isomorphism $T_3 \cong K_{3,3}$ (`completeBipartiteGraph (Fin 3) (Fin 3)`). -/
def transpositionGraphThreeIsoCompleteBipartiteThree :
    transpositionGraph 3 ≃g completeBipartiteGraph (Fin 3) (Fin 3) where
  toEquiv :=
    { toFun := fun σ ↦ if Equiv.Perm.sign σ = 1 then .inl (σ 0) else .inr (σ 0)
      invFun
        | .inl 0 => 1
        | .inl 1 => Equiv.swap 0 1 * Equiv.swap 1 2
        | .inl 2 => Equiv.swap 0 2 * Equiv.swap 1 2
        | .inr 0 => Equiv.swap 1 2
        | .inr 1 => Equiv.swap 0 1
        | .inr 2 => Equiv.swap 0 2
      left_inv := fun σ ↦ by
        rcases perm_fin_three_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      right_inv := fun x ↦ by rcases x with a | a <;> fin_cases a <;> decide }
  map_rel_iff' {u v} := by
    rw [transpositionGraph_three_adj_iff_sign_ne, completeBipartiteGraph_adj]
    rcases Int.units_eq_one_or (Equiv.Perm.sign u) with hu | hu <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign v) with hv | hv <;> simp [hu, hv]

private lemma connected_k33 : (completeBipartiteGraph (Fin 3) (Fin 3)).Connected :=
  transpositionGraphThreeIsoCompleteBipartiteThree.connected_iff.mp
    (connected_transpositionGraph 3)

private lemma k33_dist_inl_inr (a b : Fin 3) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).dist (.inl a) (.inr b) = 1 :=
  dist_eq_one_iff_adj.mpr (Or.inl ⟨rfl, rfl⟩)

private lemma k33_dist_inr_inl (a b : Fin 3) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).dist (.inr a) (.inl b) = 1 :=
  dist_eq_one_iff_adj.mpr (Or.inr ⟨rfl, rfl⟩)

private lemma k33_dist_inl_inl {a b : Fin 3} (hab : a ≠ b) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).dist (.inl a) (.inl b) = 2 := by
  have h1 : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl a) (.inr 0) := Or.inl ⟨rfl, rfl⟩
  have h2 : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inr 0) (.inl b) := Or.inr ⟨rfl, rfl⟩
  have hle : (completeBipartiteGraph (Fin 3) (Fin 3)).dist (.inl a) (.inl b) ≤ 2 :=
    dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
  have hne0 : (completeBipartiteGraph (Fin 3) (Fin 3)).dist (.inl a) (.inl b) ≠ 0 := fun h ↦
    hab (Sum.inl.inj (connected_k33.dist_eq_zero_iff.mp h))
  have hne1 : (completeBipartiteGraph (Fin 3) (Fin 3)).dist (.inl a) (.inl b) ≠ 1 := fun h ↦ by
    have ha := dist_eq_one_iff_adj.mp h
    simp at ha
  omega

private def k33SwapIso :
    completeBipartiteGraph (Fin 3) (Fin 3) ≃g completeBipartiteGraph (Fin 3) (Fin 3) where
  toEquiv :=
    { toFun := Sum.swap
      invFun := Sum.swap
      left_inv := Sum.swap_swap
      right_inv := Sum.swap_swap }
  map_rel_iff' {x y} := by rcases x with a | a <;> rcases y with b | b <;> simp

private lemma k33_dist_inr_inr {a b : Fin 3} (hab : a ≠ b) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).dist (.inr a) (.inr b) = 2 := by
  have hd : (completeBipartiteGraph (Fin 3) (Fin 3)).dist (.inr a) (.inr b) =
      (completeBipartiteGraph (Fin 3) (Fin 3)).dist (.inl a) (.inl b) :=
    (k33SwapIso.dist_eq (.inr a) (.inr b)).symm
  exact hd.trans (k33_dist_inl_inl hab)

private lemma exists_perm_map_two {α : Type*} {a b a' b' : α}
    (hab : a ≠ b) (hab' : a' ≠ b') : ∃ π : Equiv.Perm α, π a = a' ∧ π b = b' := by
  classical
  let π₁ : Equiv.Perm α := Equiv.swap a a'
  refine ⟨Equiv.swap (π₁ b) b' * π₁, ?_, Equiv.swap_apply_left (π₁ b) b'⟩
  have h1 : π₁ a = a' := Equiv.swap_apply_left a a'
  have hne1 : a' ≠ π₁ b := by rw [← h1]; exact π₁.injective.ne hab
  change Equiv.swap (π₁ b) b' (π₁ a) = a'
  rw [h1]; exact Equiv.swap_apply_of_ne_of_ne hne1 hab'

private lemma k33_put_left : ∀ x : Fin 3 ⊕ Fin 3,
    ∃ φ : completeBipartiteGraph (Fin 3) (Fin 3) ≃g completeBipartiteGraph (Fin 3) (Fin 3),
      ∃ a : Fin 3, φ x = .inl a
  | .inl a => ⟨Iso.refl, a, rfl⟩
  | .inr a => ⟨k33SwapIso, a, rfl⟩

/-- Positive counterexample at $n = 3$: $T_3 \cong K_{3,3}$ is distance-transitive. -/
theorem isDistanceTransitive_transpositionGraph_three :
    (transpositionGraph 3).IsDistanceTransitive := by
  refine (SimpleGraph.Iso.isDistanceTransitive_iff
    transpositionGraphThreeIsoCompleteBipartiteThree).mpr ?_
  rw [isDistanceTransitive_iff_connected_and_dist]
  refine ⟨connected_k33, fun u v u' v' hdist ↦ ?_⟩
  obtain ⟨φ₁, a, ha⟩ := k33_put_left u
  obtain ⟨φ₂, a', ha'⟩ := k33_put_left u'
  suffices h : ∃ ψ : completeBipartiteGraph (Fin 3) (Fin 3) ≃g
      completeBipartiteGraph (Fin 3) (Fin 3), ψ (φ₁ u) = φ₂ u' ∧ ψ (φ₁ v) = φ₂ v' by
    obtain ⟨ψ, hψu, hψv⟩ := h
    exact ⟨φ₁.trans (ψ.trans φ₂.symm), by simp [RelIso.trans_apply, hψu],
      by simp [RelIso.trans_apply, hψv]⟩
  have hdist' : (completeBipartiteGraph (Fin 3) (Fin 3)).dist (φ₁ u) (φ₁ v) =
      (completeBipartiteGraph (Fin 3) (Fin 3)).dist (φ₂ u') (φ₂ v') := by
    rw [φ₁.dist_eq, φ₂.dist_eq, hdist]
  rw [ha, ha'] at hdist' ⊢
  rcases h1 : φ₁ v with b | b <;> rcases h2 : φ₂ v' with b' | b' <;> rw [h1, h2] at hdist'
  · rcases eq_or_ne a b with rfl | hab
    · rcases eq_or_ne a' b' with rfl | hab'
      · exact ⟨completeBipartiteGraphCongr (Equiv.swap a a') 1, by simp, by simp⟩
      · simp [k33_dist_inl_inl hab'] at hdist'
    · rcases eq_or_ne a' b' with rfl | hab'
      · simp [k33_dist_inl_inl hab] at hdist'
      · obtain ⟨πL, hπa, hπb⟩ := exists_perm_map_two hab hab'
        exact ⟨completeBipartiteGraphCongr πL 1, by simp [hπa], by simp [hπb]⟩
  · rcases eq_or_ne a b with rfl | hab <;>
      simp [k33_dist_inl_inr, k33_dist_inl_inl, *] at hdist'
  · rcases eq_or_ne a' b' with rfl | hab' <;>
      simp [k33_dist_inl_inr, k33_dist_inl_inl, *] at hdist'
  · exact ⟨completeBipartiteGraphCongr (Equiv.swap a a') (Equiv.swap b b'),
      by simp, by simp⟩

/-- Positive counterexample at $n = 3$: $T_3 \cong K_{3,3}$ is distance-regular of valency $3$,
diameter $2$, and intersection array `completeBipartiteThreeArray` $(3, 2; 1, 3)$. -/
theorem isDistanceRegular_transpositionGraph_three :
    (transpositionGraph 3).IsDistanceRegular 3 2 completeBipartiteThreeArray := by
  refine (SimpleGraph.Iso.isDistanceRegular_iff
    transpositionGraphThreeIsoCompleteBipartiteThree).mpr ?_
  have hreg (v : Fin 3 ⊕ Fin 3) :
      ((completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet v).ncard = 3 := by
    rcases v with a | a
    · rw [show (completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet (.inl a) = Set.range Sum.inr
        by ext (b | b) <;> simp, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
    · rw [show (completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet (.inr a) = Set.range Sum.inl
        by ext (b | b) <;> simp, Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]
  have hdiam : (completeBipartiteGraph (Fin 3) (Fin 3)).diam = 2 := by
    rw [← transpositionGraphThreeIsoCompleteBipartiteThree.diam_eq, diam_transpositionGraph]
  have hb1_inl (a b : Fin 3) :
      (completeBipartiteGraph (Fin 3) (Fin 3)).neighborSphereCount (.inl a) (.inr b) 2 = 2 := by
    have hadj : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inr b) (.inl a) := Or.inr ⟨rfl, rfl⟩
    have hinter : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet (.inr b) ∩
        (completeBipartiteGraph (Fin 3) (Fin 3)).distSphere (.inl a) 2 =
        (completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet (.inr b) \ {.inl a} := by
      ext (c | c)
      · rw [Set.mem_inter_iff, mem_neighborSet, mem_distSphere,
          ← (connected_k33 _ _).coe_dist_eq_edist, Nat.cast_ofNat, Set.mem_sdiff,
          Set.mem_singleton_iff]
        rcases eq_or_ne a c with rfl | hac
        · simp
        · simp [k33_dist_inl_inl hac, hac.symm]
      · simp
    rw [neighborSphereCount_def, hinter, Set.ncard_sdiff (Set.singleton_subset_iff.mpr hadj),
      Set.ncard_singleton, hreg (.inr b)]
  refine ⟨connected_k33, hreg, hdiam, ?_, ?_⟩
  · intro u v i huv
    fin_cases i <;> dsimp at huv ⊢
    · have hadj : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj v u :=
        (dist_eq_one_iff_adj.mp huv).symm
      rw [neighborSphereCount_def, distSphere_zero,
        Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hadj), Set.ncard_singleton]
      rfl
    · have hsub : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet v ⊆
          (completeBipartiteGraph (Fin 3) (Fin 3)).distSphere u 1 := fun w hw ↦ by
        rw [mem_distSphere, Nat.cast_one, edist_eq_one_iff_adj]
        rcases u with a | a <;> rcases v with b | b <;> rcases w with c | c <;>
          simp [k33_dist_inl_inr, k33_dist_inr_inl] at huv hw ⊢
      rw [neighborSphereCount_def, Set.inter_eq_left.mpr hsub, hreg v]
      rfl
  · intro u v i huv
    fin_cases i <;> dsimp at huv ⊢
    · obtain rfl : u = v := connected_k33.dist_eq_zero_iff.mp huv
      rw [neighborSphereCount_def, distSphere_one, Set.inter_self, hreg u]
      rfl
    · rcases u with a | a <;> rcases v with b | b
      · rcases eq_or_ne a b with rfl | hab
        · simp at huv
        · simp [k33_dist_inl_inl hab] at huv
      · exact hb1_inl a b
      · exact ((k33SwapIso.neighborSphereCount_eq (.inr a) (.inl b) 2).symm).trans (hb1_inl a b)
      · rcases eq_or_ne a b with rfl | hab
        · simp at huv
        · simp [k33_dist_inr_inr hab] at huv

end SmallCases

/-! ### 3. Failure of Distance-Regularity for $n \ge 4$ and Refutations for $n \ge 2, 3$ -/

section LargeCasesAndRefutations

private lemma false_of_mul_swap_eq_swap_moved_four {n : ℕ} {g : Equiv.Perm (Fin n)}
    {x y p₁ p₂ c d : Fin n} (hxy : x ≠ y) (hp12 : p₁ ≠ p₂)
    (hp1x : p₁ ≠ x) (hp1y : p₁ ≠ y) (hp2x : p₂ ≠ x) (hp2y : p₂ ≠ y)
    (hm1 : (g * Equiv.swap x y) x ≠ x) (hm2 : (g * Equiv.swap x y) y ≠ y)
    (hmp1 : (g * Equiv.swap x y) p₁ ≠ p₁) (hmp2 : (g * Equiv.swap x y) p₂ ≠ p₂)
    (hmul : g * Equiv.swap x y = Equiv.swap c d) : False := by
  have hsub : ({x, y, p₁, p₂} : Finset (Fin n)) ⊆ {c, d} := by
    intro z hz
    have hmov : (g * Equiv.swap x y) z ≠ z := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    rw [hmul] at hmov
    by_contra hcd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcd
    exact hmov (Equiv.swap_apply_of_ne_of_ne hcd.1 hcd.2)
  have hcard4 : ({x, y, p₁, p₂} : Finset (Fin n)).card = 4 := by
    simp [Finset.card_insert_of_notMem, hxy, hp1x.symm, hp1y.symm, hp2x.symm, hp2y.symm, hp12]
  have hcard_le : ({x, y, p₁, p₂} : Finset (Fin n)).card ≤ ({c, d} : Finset (Fin n)).card :=
    Finset.card_le_card hsub
  have hcard2 : ({c, d} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  omega

private lemma false_of_mul_swap_eq_swap_of_two_outside {n : ℕ} {g : Equiv.Perm (Fin n)}
    {S : Finset (Fin n)} (hmov : ∀ z ∈ S, g z ≠ z)
    {x y c d : Fin n} (hxy : x ≠ y) (hrem : 1 < (S \ {x, y}).card)
    (hm1 : (g * Equiv.swap x y) x ≠ x) (hm2 : (g * Equiv.swap x y) y ≠ y)
    (hmul : g * Equiv.swap x y = Equiv.swap c d) : False := by
  obtain ⟨p₁, hp1s, p₂, hp2s, hp12⟩ := Finset.one_lt_card.mp hrem
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hp1s hp2s
  have hmp1 : (g * Equiv.swap x y) p₁ ≠ p₁ := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hp1s.2.1 hp1s.2.2]; exact hmov p₁ hp1s.1
  have hmp2 : (g * Equiv.swap x y) p₂ ≠ p₂ := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hp2s.2.1 hp2s.2.2]; exact hmov p₂ hp2s.1
  exact false_of_mul_swap_eq_swap_moved_four hxy hp12 hp1s.2.1 hp1s.2.2 hp2s.2.1 hp2s.2.2
    hm1 hm2 hmp1 hmp2 hmul

private lemma mem_neighborSphereFinset_transpositionGraph_one_iff {n : ℕ}
    {v w : Equiv.Perm (Fin n)} :
    w ∈ (transpositionGraph n).neighborSphereFinset 1 v 1 ↔
      (∃ c d, c ≠ d ∧ v * w⁻¹ = Equiv.swap c d) ∧ (∃ x y, x ≠ y ∧ w = Equiv.swap x y) := by
  rw [(connected_transpositionGraph n).mem_neighborSphereFinset_iff, dist_eq_one_iff_adj,
    adj_comm (G := transpositionGraph n) v w, transpositionGraph_adj_iff_isSwap,
    transpositionGraph_adj_iff_isSwap, inv_one, mul_one]
  rfl

private lemma transpositionGraph_neighborSphereFinset_threeCycle {n : ℕ}
    {a₀ a₁ a₂ : Fin n} (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h12 : a₁ ≠ a₂) :
    (transpositionGraph n).neighborSphereFinset 1 (Equiv.swap a₀ a₁ * Equiv.swap a₁ a₂) 1 =
      {Equiv.swap a₀ a₁, Equiv.swap a₀ a₂, Equiv.swap a₁ a₂} := by
  let v₁ : Equiv.Perm (Fin n) := Equiv.swap a₀ a₁ * Equiv.swap a₁ a₂
  let S3 : Finset (Fin n) := {a₀, a₁, a₂}
  have hv₁_0 : v₁ a₀ = a₁ := by
    simp [v₁, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01 h02]
  have hv₁_1 : v₁ a₁ = a₂ := by
    simp [v₁, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
  have hv₁_2 : v₁ a₂ = a₀ := by simp [v₁, Equiv.Perm.mul_apply]
  have hv₁_out : ∀ z : Fin n, z ≠ a₀ → z ≠ a₁ → z ≠ a₂ → v₁ z = z := fun z hz0 hz1 hz2 ↦ by
    simp [v₁, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hz1 hz2,
      Equiv.swap_apply_of_ne_of_ne hz0 hz1]
  have hv₁_mem : ∀ z ∈ S3, v₁ z ∈ S3 ∧ v₁ z ≠ z := fun z hz ↦ by
    simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with hz | hz | hz <;> subst z
    · exact ⟨Or.inr (Or.inl hv₁_0), by rw [hv₁_0]; exact h01.symm⟩
    · exact ⟨Or.inr (Or.inr hv₁_1), by rw [hv₁_1]; exact h12.symm⟩
    · exact ⟨Or.inl hv₁_2, by rw [hv₁_2]; exact h02⟩
  have hv₁_fix : ∀ z ∉ S3, v₁ z = z := fun z hz ↦ by
    simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    exact hv₁_out z hz.1 hz.2.1 hz.2.2
  have hcardS3 : S3.card = 3 := by simp [S3, Finset.card_insert_of_notMem, h01, h02, h12]
  ext w
  rw [mem_neighborSphereFinset_transpositionGraph_one_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨c, d, hcd, hmul⟩, ⟨x, y, hxy, rfl⟩⟩
    rw [Equiv.swap_inv] at hmul; by_contra hnot; simp only [not_or] at hnot
    have hstep : ∀ {u w : Fin n}, u ∈ S3 → w ∉ S3 → u ≠ w →
        v₁ * Equiv.swap u w = Equiv.swap c d → False := fun {u w} hu hw huw hmul' ↦ by
      have hsub_er : S3.erase u ⊆ S3 \ {u, w} := fun z hz ↦ by
        simp only [Finset.mem_erase] at hz
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hz.2, hz.1, fun h ↦ hw (h ▸ hz.2)⟩
      have hrem : 1 < (S3 \ {u, w}).card := by
        have hle := Finset.card_le_card hsub_er
        rw [Finset.card_erase_of_mem hu, hcardS3] at hle; omega
      exact false_of_mul_swap_eq_swap_of_two_outside (fun z hz ↦ (hv₁_mem z hz).2) huw hrem
        (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hv₁_fix w hw]; exact huw.symm)
        (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
            exact fun h ↦ hw (h ▸ (hv₁_mem u hu).1))
        hmul'
    by_cases hx : x ∈ S3 <;> by_cases hy : y ∈ S3
    · simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first
        | exact hxy rfl | exact hnot.1 rfl | exact hnot.2.1 rfl | exact hnot.2.2 rfl
        | exact hnot.1 (Equiv.swap_comm _ _) | exact hnot.2.1 (Equiv.swap_comm _ _)
        | exact hnot.2.2 (Equiv.swap_comm _ _)
    · exact hstep hx hy hxy hmul
    · rw [Equiv.swap_comm x y] at hmul; exact hstep hy hx hxy.symm hmul
    · have hrem : 1 < (S3 \ {x, y}).card := by
        have hdisj : Disjoint S3 ({x, y} : Finset (Fin n)) :=
          Finset.disjoint_left.mpr fun z hz hxy' ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxy'
          rcases hxy' with rfl | rfl <;> contradiction
        rw [Finset.sdiff_eq_self_of_disjoint hdisj, hcardS3]; omega
      exact false_of_mul_swap_eq_swap_of_two_outside (fun z hz ↦ (hv₁_mem z hz).2) hxy hrem
        (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hv₁_fix y hy]; exact hxy.symm)
        (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, hv₁_fix x hx]; exact hxy)
        hmul
  · rintro (rfl | rfl | rfl)
    · refine ⟨⟨a₀, a₂, h02, Equiv.ext fun z ↦ ?_⟩, ⟨a₀, a₁, h01, rfl⟩⟩
      simp only [Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all
    · refine ⟨⟨a₁, a₂, h12, Equiv.ext fun z ↦ ?_⟩, ⟨a₀, a₂, h02, rfl⟩⟩
      simp only [Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all
    · exact ⟨⟨a₀, a₁, h01, by simp [Equiv.swap_inv]⟩, ⟨a₁, a₂, h12, rfl⟩⟩

private lemma transpositionGraph_neighborSphereFinset_twoSwaps {n : ℕ}
    {a₀ a₁ a₂ a₃ : Fin n} (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h03 : a₀ ≠ a₃)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    (transpositionGraph n).neighborSphereFinset 1 (Equiv.swap a₀ a₁ * Equiv.swap a₂ a₃) 1 =
      {Equiv.swap a₀ a₁, Equiv.swap a₂ a₃} := by
  let v₂ : Equiv.Perm (Fin n) := Equiv.swap a₀ a₁ * Equiv.swap a₂ a₃
  let S4 : Finset (Fin n) := {a₀, a₁, a₂, a₃}
  have hv₂_0 : v₂ a₀ = a₁ := by
    simp [v₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h02 h03]
  have hv₂_1 : v₂ a₁ = a₀ := by
    simp [v₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h12 h13]
  have hv₂_2 : v₂ a₂ = a₃ := by
    simp [v₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h03.symm h13.symm]
  have hv₂_3 : v₂ a₃ = a₂ := by
    simp [v₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
  have hv₂_out : ∀ z : Fin n, z ≠ a₀ → z ≠ a₁ → z ≠ a₂ → z ≠ a₃ → v₂ z = z :=
    fun z hz0 hz1 hz2 hz3 ↦ by
      simp [v₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hz2 hz3,
        Equiv.swap_apply_of_ne_of_ne hz0 hz1]
  have hv₂_fix : ∀ z ∉ S4, v₂ z = z := fun z hz ↦ by
    simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    exact hv₂_out z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  have hpick : ∀ p ∈ S4, v₂ p ≠ p := fun p hp ↦ by
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hp | hp | hp | hp <;> subst p
    · rw [hv₂_0]; exact h01.symm
    · rw [hv₂_1]; exact h01
    · rw [hv₂_2]; exact h23.symm
    · rw [hv₂_3]; exact h23
  ext w
  rw [mem_neighborSphereFinset_transpositionGraph_one_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨c, d, hcd, hmul⟩, ⟨x, y, hxy, rfl⟩⟩
    rw [Equiv.swap_inv] at hmul; by_contra hnot; simp only [not_or] at hnot
    have hv₂_ne : ∀ u w : Fin n, u ≠ w → Equiv.swap u w ≠ Equiv.swap a₀ a₁ →
        Equiv.swap u w ≠ Equiv.swap a₂ a₃ → v₂ u ≠ w := by
      intro u w huw hne1 hne2 heq
      by_cases hu : u ∈ S4
      · simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with hu | hu | hu | hu <;> subst u
        · rw [hv₂_0] at heq; subst heq; exact hne1 rfl
        · rw [hv₂_1] at heq; subst heq; exact hne1 (Equiv.swap_comm _ _)
        · rw [hv₂_2] at heq; subst heq; exact hne2 rfl
        · rw [hv₂_3] at heq; subst heq; exact hne2 (Equiv.swap_comm _ _)
      · rw [hv₂_fix u hu] at heq; exact huw heq
    have hcardS4 : S4.card = 4 := by
      simp [S4, Finset.card_insert_of_notMem, h01, h02, h03, h12, h13, h23]
    have hcard_rem : 1 < (S4 \ {x, y}).card := by
      have := Finset.le_card_sdiff ({x, y} : Finset (Fin n)) S4
      have hxyc : ({x, y} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      rw [hcardS4] at this; omega
    exact false_of_mul_swap_eq_swap_of_two_outside hpick hxy hcard_rem
      (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
          exact hv₂_ne y x hxy.symm (by rw [Equiv.swap_comm]; exact hnot.1)
            (by rw [Equiv.swap_comm]; exact hnot.2))
      (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]; exact hv₂_ne x y hxy hnot.1 hnot.2)
      hmul
  · rintro (rfl | rfl)
    · refine ⟨⟨a₂, a₃, h23, Equiv.ext fun z ↦ ?_⟩, ⟨a₀, a₁, h01, rfl⟩⟩
      simp only [Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all
    · exact ⟨⟨a₀, a₁, h01, by simp [Equiv.swap_inv]⟩, ⟨a₂, a₃, h23, rfl⟩⟩

/-- For every $n \ge 4$, the transposition graph $T_n$ is not distance-regular: both
$(0\; 1\; 2)$ and $(0\; 1)(2\; 3)$ have distance $2$ from $1$, yet $(0\; 1\; 2)$ has $3$ common
neighbors with $1$ whereas $(0\; 1)(2\; 3)$ has $2$ common neighbors with $1$. -/
theorem not_isDistanceRegular_transpositionGraph {n : ℕ} (hn : 4 ≤ n) (k ρ : ℕ)
    (arr : IntersectionArray ρ) :
    ¬ (transpositionGraph n).IsDistanceRegular k ρ arr := by
  intro hDR
  let a₀ : Fin n := ⟨0, by omega⟩
  let a₁ : Fin n := ⟨1, by omega⟩
  let a₂ : Fin n := ⟨2, by omega⟩
  let a₃ : Fin n := ⟨3, by omega⟩
  have hne : ∀ {i j : ℕ} (hi : i < n) (hj : j < n),
      i ≠ j → (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ := fun _ _ h heq ↦ h (congrArg Fin.val heq)
  have h01 : a₀ ≠ a₁ := hne _ _ (by decide)
  have h02 : a₀ ≠ a₂ := hne _ _ (by decide)
  have h03 : a₀ ≠ a₃ := hne _ _ (by decide)
  have h12 : a₁ ≠ a₂ := hne _ _ (by decide)
  have h13 : a₁ ≠ a₃ := hne _ _ (by decide)
  have h23 : a₂ ≠ a₃ := hne _ _ (by decide)
  let v₁ : Equiv.Perm (Fin n) := Equiv.swap a₀ a₁ * Equiv.swap a₁ a₂
  let v₂ : Equiv.Perm (Fin n) := Equiv.swap a₀ a₁ * Equiv.swap a₂ a₃
  have hadj_swap : ∀ {u v : Equiv.Perm (Fin n)} {a b : Fin n},
      a ≠ b → v * u⁻¹ = Equiv.swap a b → (transpositionGraph n).Adj u v := fun hab heq ↦ by
    rw [transpositionGraph_adj_iff_isSwap]; exact ⟨_, _, hab, heq⟩
  have dist_two : ∀ {v s : Equiv.Perm (Fin n)}, v ≠ 1 → Equiv.Perm.sign v = 1 →
      (transpositionGraph n).Adj 1 s → (transpositionGraph n).Adj s v →
      (transpositionGraph n).dist 1 v = 2 := by
    intro v s hv1 hsign h1s hsv
    have hle : (transpositionGraph n).dist 1 v ≤ 2 :=
      dist_le (Walk.cons h1s (Walk.cons hsv Walk.nil))
    have hne0 : (transpositionGraph n).dist 1 v ≠ 0 := fun h ↦
      hv1 ((connected_transpositionGraph n).dist_eq_zero_iff.mp h).symm
    have hne1 : (transpositionGraph n).dist 1 v ≠ 1 := fun h ↦ by
      have hadj : (transpositionGraph n).Adj 1 v := dist_eq_one_iff_adj.mp h
      rw [transpositionGraph_adj_iff_isSwap, inv_one, mul_one] at hadj
      have hs := Equiv.Perm.IsSwap.sign_eq hadj; rw [hsign] at hs; exact absurd hs (by decide)
    omega
  have hv₁_dist : (transpositionGraph n).dist 1 v₁ = 2 :=
    dist_two
      (fun h ↦ h01 (by simpa [v₁, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01 h02]
        using (Equiv.Perm.congr_fun h a₀).symm))
      (by simp [v₁, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h12])
      (hadj_swap (u := 1) h12 (by simp))
      (hadj_swap (u := Equiv.swap a₁ a₂) h01 (by simp [v₁, Equiv.swap_inv, mul_assoc]))
  have hv₂_dist : (transpositionGraph n).dist 1 v₂ = 2 :=
    dist_two
      (fun h ↦ h01 (by simpa [v₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h02 h03]
        using (Equiv.Perm.congr_fun h a₀).symm))
      (by simp [v₂, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h23])
      (hadj_swap (u := 1) h23 (by simp))
      (hadj_swap (u := Equiv.swap a₂ a₃) h01 (by simp [v₂, Equiv.swap_inv, mul_assoc]))
  have hne01_02 : Equiv.swap a₀ a₁ ≠ Equiv.swap a₀ a₂ :=
    ne_of_apply_ne (fun σ ↦ σ a₀) <| by
      rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
      exact h12
  have hne01_12 : Equiv.swap a₀ a₁ ≠ Equiv.swap a₁ a₂ :=
    ne_of_apply_ne (fun σ ↦ σ a₀) <| by
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h01 h02]
      exact h01.symm
  have hne02_12 : Equiv.swap a₀ a₂ ≠ Equiv.swap a₁ a₂ :=
    ne_of_apply_ne (fun σ ↦ σ a₀) <| by
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h01 h02]
      exact h02.symm
  have hne01_23 : Equiv.swap a₀ a₁ ≠ Equiv.swap a₂ a₃ :=
    ne_of_apply_ne (fun σ ↦ σ a₀) <| by
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h02 h03]
      exact h01.symm
  have hcount₁ : (transpositionGraph n).neighborSphereCount 1 v₁ 1 = 3 := by
    rw [neighborSphereCount_eq_card_neighborSphereFinset,
      transpositionGraph_neighborSphereFinset_threeCycle h01 h02 h12]
    simp [Finset.card_insert_of_notMem, hne01_02, hne01_12, hne02_12]
  have hcount₂ : (transpositionGraph n).neighborSphereCount 1 v₂ 1 = 2 := by
    rw [neighborSphereCount_eq_card_neighborSphereFinset,
      transpositionGraph_neighborSphereFinset_twoSwaps h01 h02 h03 h12 h13 h23]
    simp [Finset.card_insert_of_notMem, hne01_23]
  have hc_val1 := hDR.cVal_spec (u := 1) (v := v₁) (l := 2) (by decide) hv₁_dist
  have hc_val2 := hDR.cVal_spec (u := 1) (v := v₂) (l := 2) (by decide) hv₂_dist
  simp only [Nat.reduceSub] at hc_val1 hc_val2
  omega

/-- For every $n \ge 4$, the transposition graph $T_n$ is not distance-transitive. -/
theorem not_isDistanceTransitive_transpositionGraph {n : ℕ} (hn : 4 ≤ n) :
    ¬ (transpositionGraph n).IsDistanceTransitive := fun hDT ↦
  let ⟨k, arr, hDR⟩ := hDT.exists_isDistanceRegular
  not_isDistanceRegular_transpositionGraph hn k _ arr hDR

/-- Refutation of the unqualified $n \ge 2$ non-distance-regularity claim ($T_2$ is
distance-regular). -/
theorem not_forall_two_le_not_isDistanceRegular_transpositionGraph :
    ¬ (∀ n : ℕ, 2 ≤ n → ∀ k ρ (arr : IntersectionArray ρ),
      ¬ (transpositionGraph n).IsDistanceRegular k ρ arr) := fun h ↦
  h 2 (by decide) 1 1 completeTwoArray isDistanceRegular_transpositionGraph_two

/-- Refutation of the unqualified $n \ge 2$ non-distance-transitivity claim ($T_2$ is
distance-transitive). -/
theorem not_forall_two_le_not_isDistanceTransitive_transpositionGraph :
    ¬ (∀ n : ℕ, 2 ≤ n → ¬ (transpositionGraph n).IsDistanceTransitive) := fun h ↦
  h 2 (by decide) isDistanceTransitive_transpositionGraph_two

/-- Refutation of the $n \ge 3$ non-distance-regularity claim ($T_3 \cong K_{3,3}$ is
distance-regular). -/
theorem not_forall_three_le_not_isDistanceRegular_transpositionGraph :
    ¬ (∀ n : ℕ, 3 ≤ n → ∀ k ρ (arr : IntersectionArray ρ),
      ¬ (transpositionGraph n).IsDistanceRegular k ρ arr) := fun h ↦
  h 3 (by decide) 3 2 completeBipartiteThreeArray isDistanceRegular_transpositionGraph_three

/-- Refutation of the $n \ge 3$ non-distance-transitivity claim ($T_3 \cong K_{3,3}$ is
distance-transitive). -/
theorem not_forall_three_le_not_isDistanceTransitive_transpositionGraph :
    ¬ (∀ n : ℕ, 3 ≤ n → ¬ (transpositionGraph n).IsDistanceTransitive) := fun h ↦
  h 3 (by decide) isDistanceTransitive_transpositionGraph_three

end LargeCasesAndRefutations

end Papers.arxiv_2306_01627
