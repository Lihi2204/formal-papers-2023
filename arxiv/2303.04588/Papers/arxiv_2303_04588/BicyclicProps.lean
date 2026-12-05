module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianfen Liao, Weijun Liu, "The group vertex
   magicness of unicyclic and bicyclic graphs", arXiv:2303.04588,
   https://arxiv.org/abs/2303.04588. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2303_04588.GeneralizedSun

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Section 4: Vertex Magicness of Diameter-3 Bicyclic Graph Families (`arXiv:2303.04588v2`)

Formalizes Propositions 4.1–4.14 and Corollaries 4.6 and 4.11 of Qianfen Liao and Weijun Liu,
*The group vertex magicness of unicyclic graphs and bicyclic graphs* (`arXiv:2303.04588v2`),
characterizing `A`-vertex magicness and group vertex magicness across all fourteen bicyclic graph
families `bicyclicM1`–`bicyclicM14` of Figure 4, together with verified counterexamples for the
statement discrepancies in Propositions 4.1 and 4.4. All results are proved under standard Lean
axioms.

## Main declarations

- `prop_4_1_bicyclicM1_isVertexMagic_iff`, `prop_4_1_counterexample_zmod_three`
- `prop_4_2_bicyclicM2_isVertexMagic_iff`
- `prop_4_3_bicyclicM3_not_isVertexMagic`
- `prop_4_4_bicyclicM4_isVertexMagic_iff`, `prop_4_4_counterexample_zmod_three`
- `prop_4_5_bicyclicM5_isVertexMagic_iff`
- `not_hasGroupSquare_zmod_two_prod`, `cor_4_6_bicyclicM1_not_isGroupVertexMagic`,
  `cor_4_6_bicyclicM2_not_isGroupVertexMagic`, `cor_4_6_bicyclicM4_not_isGroupVertexMagic`,
  `cor_4_6_bicyclicM5_not_isGroupVertexMagic`
- `prop_4_7_bicyclicM6_not_isVertexMagic`, `prop_4_7_bicyclicM7_not_isVertexMagic`,
  `prop_4_7_bicyclicM8_not_isVertexMagic`
- `prop_4_8_bicyclicM9_isVertexMagic_iff`
- `prop_4_9_bicyclicM10_isVertexMagic_iff`, `not_isGroupVertexMagic_m10Core`
- `prop_4_10_bicyclicM12_isVertexMagic_iff`
- `cor_4_11_bicyclicM9_not_isGroupVertexMagic`, `cor_4_11_bicyclicM10_not_isGroupVertexMagic`,
  `cor_4_11_bicyclicM12_not_isGroupVertexMagic`, `cor_4_11_bicyclicM14_not_isGroupVertexMagic`
- `prop_4_12_bicyclicM11_isVertexMagic_iff`, `prop_4_12_bicyclicM11_zero_isGroupVertexMagic`,
  `isGroupVertexMagic_m11Core`, `isBicyclic_m11Core`, `diam_m11Core`,
  `isBicyclic_bicyclicM11_zero`, `diam_bicyclicM11_zero`
- `prop_4_13_bicyclicM14_isVertexMagic_iff`
- `prop_4_14_bicyclicM13_not_isVertexMagic`

## Source correspondence

Section 4 (lines 475–719) of
`The-group-vertex-magicness-of-unicyclic-and-bicyclic-graphs.tex`
(`arXiv:2303.04588v2`).

## Formalization Notes

See `README.md#formalization-notes` for Propositions 4.1
(`prop_4_1_counterexample_zmod_three`) and 4.4 (`prop_4_4_counterexample_zmod_three`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2303_04588

open SimpleGraph

/-! ### 1. Internal Helpers for `attachPendants` Labelings and Small Bicyclic Cores -/

private def attachPendantsIsoOfZero {W : Type*} {B : SimpleGraph W} {count : W → ℕ}
    (hc : ∀ w : W, count w = 0) : B.attachPendants count ≃g B :=
  (attachPendantsCongr (Iso.refl (G := B)) hc).trans B.attachPendantsZeroIso

private lemma iso_diam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.diam = H.diam := by
  rw [diam_def, diam_def]
  congr 1
  refine le_antisymm (iSup_le fun p ↦ ?_) (iSup_le fun q ↦ ?_)
  · rw [← e.edist_eq p.1 p.2]
    exact le_iSup (fun r : W × W ↦ H.edist r.1 r.2) (e p.1, e p.2)
  · rw [← e.symm.edist_eq q.1 q.2]
    exact le_iSup (fun r : V × V ↦ G.edist r.1 r.2) (e.symm q.1, e.symm q.2)

private lemma edist_trans {V : Type*} {G : SimpleGraph V} (u v w : V) :
    G.edist u w ≤ G.edist u v + G.edist v w :=
  SimpleGraph.edist_triangle

private lemma diam_eq_three_of_ediam_bounds {V : Type*} {G : SimpleGraph V}
    (hle : ∀ u v : V, G.edist u v ≤ 3) {u₀ v₀ : V} (hne : u₀ ≠ v₀) (hnadj : ¬ G.Adj u₀ v₀)
    (hcn : G.commonNeighbors u₀ v₀ = ∅) : G.diam = 3 := by
  have hge3 : (3 : ℕ∞) ≤ G.edist u₀ v₀ :=
    Order.succ_le_of_lt (two_lt_edist_iff.mpr ⟨hne, hnadj, hcn⟩)
  have hediam : G.ediam = 3 :=
    le_antisymm (ediam_le_of_edist_le hle) (hge3.trans edist_le_ediam)
  have htop : G.ediam ≠ ⊤ := by simp [hediam]
  exact Nat.cast_injective ((G.natCast_diam_eq_ediam_iff.mpr htop).trans hediam)

private lemma connected_of_forall_reachable_zero {n : ℕ} {B : SimpleGraph (Fin (n + 1))}
    (h : ∀ v : Fin (n + 1), B.Reachable 0 v) : B.Connected where
  preconnected u v := (h u).symm.trans (h v)

private lemma fin4_all {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ w : Fin 4, P w := fun w ↦ by fin_cases w <;> assumption

private lemma fin5_all {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) : ∀ w : Fin 5, P w := fun w ↦ by fin_cases w <;> assumption

private lemma fin6_all {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) : ∀ w : Fin 6, P w := fun w ↦ by fin_cases w <;> assumption

private lemma fin7_all {P : Fin 7 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) : ∀ w : Fin 7, P w := fun w ↦ by fin_cases w <;> assumption

private lemma apply_inl_eq_of_count_ne_zero {W A : Type*} [Fintype W] {B : SimpleGraph W}
    {count : W → ℕ} [DecidableRel (B.attachPendants count).Adj] [AddCommGroup A]
    {ℓ : (W ⊕ Σ w : W, Fin (count w)) → A} {μ : A}
    (hℓ : (B.attachPendants count).IsVertexMagicLabeling ℓ μ) {w : W} (hw : count w ≠ 0) :
    ℓ (Sum.inl w) = μ :=
  hℓ.apply_eq_of_isSupportVertex (isSupportVertex_iff.mpr
    ⟨Sum.inr ⟨w, ⟨0, Nat.pos_of_ne_zero hw⟩⟩,
      (attachPendants_adj_inl_inr B count w _).mpr rfl,
      isLeaf_attachPendants_inr B count _⟩)

private lemma magicConstant_ne_zero_of_count_ne_zero {W A : Type*} [Fintype W] {B : SimpleGraph W}
    {count : W → ℕ} [DecidableRel (B.attachPendants count).Adj] [AddCommGroup A]
    {ℓ : (W ⊕ Σ w : W, Fin (count w)) → A} {μ : A}
    (hℓ : (B.attachPendants count).IsVertexMagicLabeling ℓ μ) {w : W} (hw : count w ≠ 0) :
    μ ≠ 0 :=
  hℓ.magicConstant_ne_zero_of_isSupportVertex (isSupportVertex_iff.mpr
    ⟨Sum.inr ⟨w, ⟨0, Nat.pos_of_ne_zero hw⟩⟩,
      (attachPendants_adj_inl_inr B count w _).mpr rfl,
      isLeaf_attachPendants_inr B count _⟩)

private lemma nbSum_eq_1 {n : ℕ} {A : Type*} [AddCommMonoid A] {B : SimpleGraph (Fin n)}
    [DecidableRel B.Adj] (f : Fin n → A) {w : Fin n} (a : Fin n)
    (h : B.neighborFinset w = {a}) :
    B.neighborSum f w = f a := by
  rw [neighborSum_def, h, Finset.sum_singleton]

private lemma nbSum_eq_2 {n : ℕ} {A : Type*} [AddCommMonoid A] {B : SimpleGraph (Fin n)}
    [DecidableRel B.Adj] (f : Fin n → A) {w : Fin n} (a b : Fin n) (hab : a ≠ b)
    (h : B.neighborFinset w = {a, b}) :
    B.neighborSum f w = f a + f b := by
  rw [neighborSum_def, h, Finset.sum_pair hab]

private lemma nbSum_eq_3 {n : ℕ} {A : Type*} [AddCommMonoid A] {B : SimpleGraph (Fin n)}
    [DecidableRel B.Adj] (f : Fin n → A) {w : Fin n} (a b c : Fin n)
    (ha : a ∉ ({b, c} : Finset (Fin n))) (hbc : b ≠ c)
    (h : B.neighborFinset w = {a, b, c}) :
    B.neighborSum f w = f a + (f b + f c) := by
  rw [neighborSum_def, h, Finset.sum_insert ha, Finset.sum_pair hbc]

private lemma nbSum_eq_4 {n : ℕ} {A : Type*} [AddCommMonoid A] {B : SimpleGraph (Fin n)}
    [DecidableRel B.Adj] (f : Fin n → A) {w : Fin n} (a b c d : Fin n)
    (ha : a ∉ ({b, c, d} : Finset (Fin n))) (hb : b ∉ ({c, d} : Finset (Fin n))) (hcd : c ≠ d)
    (h : B.neighborFinset w = {a, b, c, d}) :
    B.neighborSum f w = f a + (f b + (f c + f d)) := by
  rw [neighborSum_def, h, Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_pair hcd]

private lemma nbSum_eq_5 {n : ℕ} {A : Type*} [AddCommMonoid A] {B : SimpleGraph (Fin n)}
    [DecidableRel B.Adj] (f : Fin n → A) {w : Fin n} (a b c d e : Fin n)
    (ha : a ∉ ({b, c, d, e} : Finset (Fin n))) (hb : b ∉ ({c, d, e} : Finset (Fin n)))
    (hc : c ∉ ({d, e} : Finset (Fin n))) (hde : d ≠ e)
    (h : B.neighborFinset w = {a, b, c, d, e}) :
    B.neighborSum f w = f a + (f b + (f c + (f d + f e))) := by
  rw [neighborSum_def, h, Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_insert hc,
    Finset.sum_pair hde]

private lemma inl_sum_eq_of_zero {W A : Type*} [Fintype W] {B : SimpleGraph W}
    [DecidableRel B.Adj] {count : W → ℕ} [DecidableRel (B.attachPendants count).Adj]
    [AddCommGroup A] {ℓ : (W ⊕ Σ w : W, Fin (count w)) → A} {μ : A}
    (hℓ : (B.attachPendants count).IsVertexMagicLabeling ℓ μ) (w : W) (hw : count w = 0) :
    B.neighborSum (fun u ↦ ℓ (Sum.inl u)) w = μ := by
  have h := (isVertexMagicLabeling_iff.mp hℓ).2 (Sum.inl w)
  rw [neighborSum_attachPendants_inl] at h
  have h0 : ∑ i : Fin (count w), ℓ (Sum.inr ⟨w, i⟩) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ False.elim (Nat.not_lt_zero i.1 (hw ▸ i.2))
  rwa [h0, add_zero] at h

private lemma inl_eq_2 {n : ℕ} {A : Type*} [AddCommGroup A] {B : SimpleGraph (Fin n)}
    [DecidableRel B.Adj] {count : Fin n → ℕ} [DecidableRel (B.attachPendants count).Adj]
    {ℓ : (Fin n ⊕ Σ w : Fin n, Fin (count w)) → A} {μ : A}
    (hℓ : (B.attachPendants count).IsVertexMagicLabeling ℓ μ) (w a b : Fin n) (hw : count w = 0)
    (hab : a ≠ b) (hnb : B.neighborFinset w = {a, b}) :
    ℓ (Sum.inl a) + ℓ (Sum.inl b) = μ :=
  (nbSum_eq_2 (fun u ↦ ℓ (Sum.inl u)) a b hab hnb).symm.trans (inl_sum_eq_of_zero hℓ w hw)

private lemma inl_eq_3 {n : ℕ} {A : Type*} [AddCommGroup A] {B : SimpleGraph (Fin n)}
    [DecidableRel B.Adj] {count : Fin n → ℕ} [DecidableRel (B.attachPendants count).Adj]
    {ℓ : (Fin n ⊕ Σ w : Fin n, Fin (count w)) → A} {μ : A}
    (hℓ : (B.attachPendants count).IsVertexMagicLabeling ℓ μ) (w a b c : Fin n) (hw : count w = 0)
    (ha : a ∉ ({b, c} : Finset (Fin n))) (hbc : b ≠ c) (hnb : B.neighborFinset w = {a, b, c}) :
    ℓ (Sum.inl a) + (ℓ (Sum.inl b) + ℓ (Sum.inl c)) = μ :=
  (nbSum_eq_3 (fun u ↦ ℓ (Sum.inl u)) a b c ha hbc hnb).symm.trans (inl_sum_eq_of_zero hℓ w hw)

private lemma inl_eq_4 {n : ℕ} {A : Type*} [AddCommGroup A] {B : SimpleGraph (Fin n)}
    [DecidableRel B.Adj] {count : Fin n → ℕ} [DecidableRel (B.attachPendants count).Adj]
    {ℓ : (Fin n ⊕ Σ w : Fin n, Fin (count w)) → A} {μ : A}
    (hℓ : (B.attachPendants count).IsVertexMagicLabeling ℓ μ) (w a b c d : Fin n)
    (hw : count w = 0) (ha : a ∉ ({b, c, d} : Finset (Fin n)))
    (hb : b ∉ ({c, d} : Finset (Fin n))) (hcd : c ≠ d)
    (hnb : B.neighborFinset w = {a, b, c, d}) :
    ℓ (Sum.inl a) + (ℓ (Sum.inl b) + (ℓ (Sum.inl c) + ℓ (Sum.inl d))) = μ :=
  (nbSum_eq_4 (fun u ↦ ℓ (Sum.inl u)) a b c d ha hb hcd hnb).symm.trans
    (inl_sum_eq_of_zero hℓ w hw)

private lemma inl_eq_5 {n : ℕ} {A : Type*} [AddCommGroup A] {B : SimpleGraph (Fin n)}
    [DecidableRel B.Adj] {count : Fin n → ℕ} [DecidableRel (B.attachPendants count).Adj]
    {ℓ : (Fin n ⊕ Σ w : Fin n, Fin (count w)) → A} {μ : A}
    (hℓ : (B.attachPendants count).IsVertexMagicLabeling ℓ μ) (w a b c d e : Fin n)
    (hw : count w = 0) (ha : a ∉ ({b, c, d, e} : Finset (Fin n)))
    (hb : b ∉ ({c, d, e} : Finset (Fin n))) (hc : c ∉ ({d, e} : Finset (Fin n))) (hde : d ≠ e)
    (hnb : B.neighborFinset w = {a, b, c, d, e}) :
    ℓ (Sum.inl a) + (ℓ (Sum.inl b) + (ℓ (Sum.inl c) + (ℓ (Sum.inl d) + ℓ (Sum.inl e)))) = μ :=
  (nbSum_eq_5 (fun u ↦ ℓ (Sum.inl u)) a b c d e ha hb hc hde hnb).symm.trans
    (inl_sum_eq_of_zero hℓ w hw)

private lemma count_eq_zero_of_nb2 {n : ℕ} {A : Type*} [AddCommGroup A] {B : SimpleGraph (Fin n)}
    [DecidableRel B.Adj] {count : Fin n → ℕ} [DecidableRel (B.attachPendants count).Adj]
    {ℓ : (Fin n ⊕ Σ w : Fin n, Fin (count w)) → A} {μ : A}
    (hℓ : (B.attachPendants count).IsVertexMagicLabeling ℓ μ) (w u v : Fin n) (hw : count w = 0)
    (huv : u ≠ v) (hnb : B.neighborFinset w = {u, v}) :
    count u = 0 := by
  by_contra hne0
  have hu : ℓ (Sum.inl u) = μ := apply_inl_eq_of_count_ne_zero hℓ hne0
  have hsum : ℓ (Sum.inl u) + ℓ (Sum.inl v) = μ := inl_eq_2 hℓ w u v hw huv hnb
  rw [hu] at hsum
  exact (isVertexMagicLabeling_iff.mp hℓ).1 (Sum.inl v)
    (add_left_cancel (hsum.trans (add_zero μ).symm))

private lemma isVertexMagic_attachPendants_of_zero {W A : Type*} [Fintype W] {B : SimpleGraph W}
    [DecidableRel B.Adj] {count : W → ℕ} [DecidableRel (B.attachPendants count).Adj]
    [AddCommGroup A] (hc : ∀ w : W, count w = 0) (f : W → A) (μ : A)
    (hf : ∀ w : W, f w ≠ 0) (hsum : ∀ w : W, B.neighborSum f w = μ) :
    (B.attachPendants count).IsVertexMagic A := by
  let ℓ : (W ⊕ Σ w : W, Fin (count w)) → A := fun x ↦ match x with
    | Sum.inl w => f w
    | Sum.inr ⟨w, i⟩ => False.elim (Nat.not_lt_zero i.1 (hc w ▸ i.2))
  refine isVertexMagic_iff.mpr ⟨ℓ, μ, isVertexMagicLabeling_iff.mpr ⟨?_, ?_⟩⟩
  · rintro (w | ⟨w, i⟩)
    · exact hf w
    · exact False.elim (Nat.not_lt_zero i.1 (hc w ▸ i.2))
  · rintro (w | ⟨w, i⟩)
    · rw [neighborSum_attachPendants_inl]
      have h0 : ∑ j : Fin (count w), ℓ (Sum.inr ⟨w, j⟩) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ False.elim (Nat.not_lt_zero j.1 (hc w ▸ j.2))
      rw [h0, add_zero]
      exact hsum w
    · exact False.elim (Nat.not_lt_zero i.1 (hc w ▸ i.2))

private lemma isVertexMagic_attachPendants_of_sums {W A : Type*} [Fintype W] {B : SimpleGraph W}
    [DecidableRel B.Adj] {count : W → ℕ} [DecidableRel (B.attachPendants count).Adj]
    [AddCommGroup A] (f s : W → A) (μ : A) (hf : ∀ w : W, f w ≠ 0)
    (hsup : ∀ w : W, count w ≠ 0 → f w = μ)
    (hs : ∀ w : W, (count w = 0 ∧ s w = 0) ∨
      ∃ fp : Fin (count w) → A, (∀ i, fp i ≠ 0) ∧ ∑ i, fp i = s w)
    (hsum : ∀ w : W, B.neighborSum f w + s w = μ) :
    (B.attachPendants count).IsVertexMagic A := by
  have hex : ∀ w : W, ∃ fp : Fin (count w) → A, (∀ i, fp i ≠ 0) ∧ ∑ i, fp i = s w := by
    intro w
    rcases hs w with ⟨hc0, hs0⟩ | hfp
    · refine ⟨fun i ↦ False.elim (Nat.not_lt_zero i.1 (hc0 ▸ i.2)),
        fun i ↦ False.elim (Nat.not_lt_zero i.1 (hc0 ▸ i.2)), ?_⟩
      rw [hs0]
      exact Finset.sum_eq_zero fun i _ ↦ False.elim (Nat.not_lt_zero i.1 (hc0 ▸ i.2))
    · exact hfp
  choose fp hfp_ne hfp_sum using hex
  let ℓ : (W ⊕ Σ w : W, Fin (count w)) → A := fun x ↦ match x with
    | Sum.inl w => f w
    | Sum.inr ⟨w, i⟩ => fp w i
  refine isVertexMagic_iff.mpr ⟨ℓ, μ, isVertexMagicLabeling_iff.mpr ⟨?_, ?_⟩⟩
  · rintro (w | ⟨w, i⟩)
    · exact hf w
    · exact hfp_ne w i
  · rintro (w | ⟨w, i⟩)
    · rw [neighborSum_attachPendants_inl]
      change B.neighborSum f w + ∑ j : Fin (count w), fp w j = μ
      rw [hfp_sum w]
      exact hsum w
    · rw [neighborSum_attachPendants_inr]
      exact hsup w (Nat.ne_of_gt i.pos)

/-! ### 2. Bicyclic Families `M_1`–`M_5` -/

/-- For any finite additive abelian group `A` with `3 ≤ Fintype.card A` and `p₂ ≠ 0 ∨ p₃ ≠ 0`,
`bicyclicM1 p₁ p₂ p₃` is `A`-vertex magic if and only if `p₁ = 0`, `p₂ ≠ 0`, `p₃ ≠ 0`, and there
exists `h : A` with `2 • h ≠ 0` and `3 • h ≠ 0`. -/
theorem prop_4_1_bicyclicM1_isVertexMagic_iff {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : 3 ≤ Fintype.card A) {p₁ p₂ p₃ : ℕ} (hp : p₂ ≠ 0 ∨ p₃ ≠ 0) :
    (bicyclicM1 p₁ p₂ p₃).IsVertexMagic A ↔
      p₁ = 0 ∧ p₂ ≠ 0 ∧ p₃ ≠ 0 ∧ ∃ h : A, 2 • h ≠ 0 ∧ 3 • h ≠ 0 := by
  refine ⟨fun hMagic ↦ ?_, fun ⟨hp₁, hp₂, hp₃, h, h2h, h3h⟩ ↦ ?_⟩
  · obtain ⟨ℓ, g, hℓ⟩ := isVertexMagic_iff.mp hMagic
    have hne := (isVertexMagicLabeling_iff.mp hℓ).1
    have hp₁ : p₁ = 0 := count_eq_zero_of_nb2 hℓ 3 0 4 rfl (by decide) (by decide)
    have hp₂ : p₂ ≠ 0 := fun hz₂ ↦
      hp.resolve_left (not_not.mpr hz₂)
        (count_eq_zero_of_nb2 hℓ 1 2 0 hz₂ (by decide) (by decide))
    have hp₃ : p₃ ≠ 0 := fun hz₃ ↦
      hp₂ (count_eq_zero_of_nb2 hℓ 2 1 0 hz₃ (by decide) (by decide))
    have hf1 : ℓ (Sum.inl 1) = g := apply_inl_eq_of_count_ne_zero hℓ (w := 1) hp₂
    have hf2 : ℓ (Sum.inl 2) = g := apply_inl_eq_of_count_ne_zero hℓ (w := 2) hp₃
    have hg0 : g ≠ 0 := magicConstant_ne_zero_of_count_ne_zero hℓ (w := 1) hp₂
    have hw3 := inl_eq_2 hℓ 3 0 4 rfl (by decide) (by decide)
    have hw4 := inl_eq_2 hℓ 4 0 3 rfl (by decide) (by decide)
    have hw0 := inl_eq_4 hℓ 0 1 2 3 4 hp₁ (by decide) (by decide) (by decide) (by decide)
    have hf43 : ℓ (Sum.inl 4) = ℓ (Sum.inl 3) := add_left_cancel (hw3.trans hw4.symm)
    have hg2 : 2 • (-ℓ (Sum.inl 3)) = g := by
      rw [hf1, hf2, hf43] at hw0
      apply eq_of_sub_eq_zero
      calc 2 • (-ℓ (Sum.inl 3)) - g
          = g - (g + (g + (ℓ (Sum.inl 3) + ℓ (Sum.inl 3)))) := by abel
        _ = g - g := by rw [hw0]
        _ = 0 := sub_self g
    have hf0_eq : ℓ (Sum.inl 0) = 3 • (-ℓ (Sum.inl 3)) := by
      have h0 : ℓ (Sum.inl 0) = g - ℓ (Sum.inl 3) := eq_sub_of_add_eq hw4
      rw [h0, ← hg2]; abel
    exact ⟨hp₁, hp₂, hp₃, -ℓ (Sum.inl 3), hg2.symm ▸ hg0, hf0_eq ▸ hne (Sum.inl 0)⟩
  · subst hp₁
    have hh0 : h ≠ 0 := ne_zero_of_two_nsmul_ne_zero h2h
    have hn3h : -(3 • h) ≠ 0 := neg_ne_zero.mpr h3h
    let f : Fin 5 → A := ![3 • h, 2 • h, 2 • h, -h, -h]
    let s : Fin 5 → A := ![0, -(3 • h), -(3 • h), 0, 0]
    refine isVertexMagic_attachPendants_of_sums f s (2 • h)
      (fin5_all h3h h2h h2h (neg_ne_zero.mpr hh0) (neg_ne_zero.mpr hh0))
      (fin5_all (fun hc ↦ absurd rfl hc) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun hc ↦ absurd rfl hc) (fun hc ↦ absurd rfl hc))
      (fin5_all (Or.inl ⟨rfl, rfl⟩)
        (Or.inr (lemma_2_4_exists_nonzero_sum_of_one_le hA hn3h (Nat.one_le_iff_ne_zero.mpr hp₂)))
        (Or.inr (lemma_2_4_exists_nonzero_sum_of_one_le hA hn3h (Nat.one_le_iff_ne_zero.mpr hp₃)))
        (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
      (fin5_all ?_ ?_ ?_ ?_ ?_)
    · rw [nbSum_eq_4 f 1 2 3 4 (by decide) (by decide) (by decide) (by decide)]
      simp [f, s]; abel
    · rw [nbSum_eq_2 f 0 2 (by decide) (by decide)]; simp [f, s]
    · rw [nbSum_eq_2 f 0 1 (by decide) (by decide)]; simp [f, s]
    · rw [nbSum_eq_2 f 0 4 (by decide) (by decide)]; simp [f, s]; abel
    · rw [nbSum_eq_2 f 0 3 (by decide) (by decide)]; simp [f, s]; abel

private lemma isBicyclic_m1Core : m1Core.IsBicyclic := by
  rw [isBicyclic_iff]
  refine ⟨connected_of_forall_reachable_zero (fin5_all (Reachable.refl _)
    (Adj.reachable (by decide)) (Adj.reachable (by decide))
    (Adj.reachable (by decide)) (Adj.reachable (by decide))), by decide⟩

private lemma diam_bicyclicM1_zero_one_one : (bicyclicM1 0 1 1).diam = 3 := by
  let G := bicyclicM1 0 1 1
  have hinl0 : ∀ w : Fin 5, G.edist (Sum.inl w) (Sum.inl 0) ≤ 1 :=
    fin5_all (edist_le_one_iff_adj_or_eq.mpr (Or.inr rfl))
      (edist_le_one_iff_adj_or_eq.mpr
        (Or.inl ((attachPendants_adj_inl_inl _ _ _ _).mpr (by decide))))
      (edist_le_one_iff_adj_or_eq.mpr
        (Or.inl ((attachPendants_adj_inl_inl _ _ _ _).mpr (by decide))))
      (edist_le_one_iff_adj_or_eq.mpr
        (Or.inl ((attachPendants_adj_inl_inl _ _ _ _).mpr (by decide))))
      (edist_le_one_iff_adj_or_eq.mpr
        (Or.inl ((attachPendants_adj_inl_inl _ _ _ _).mpr (by decide))))
  have hany0 : ∀ x, G.edist x (Sum.inl 0) ≤ 2 := by
    rintro (w | ⟨w, i⟩)
    · exact (hinl0 w).trans (by decide)
    · have hadj : G.edist (Sum.inr ⟨w, i⟩) (Sum.inl w) ≤ 1 :=
        edist_le_one_iff_adj_or_eq.mpr (Or.inl ((attachPendants_adj_inr_inl _ _ _ _).mpr rfl))
      exact (edist_trans _ (Sum.inl w) _).trans (add_le_add hadj (hinl0 w))
  have hpend12 : ∀ (w : Fin 5), Fin (![0, 1, 1, 0, 0] w) → w = 1 ∨ w = 2 :=
    fin5_all (fun k ↦ False.elim (Nat.not_lt_zero _ k.2)) (fun _ ↦ Or.inl rfl)
      (fun _ ↦ Or.inr rfl) (fun k ↦ False.elim (Nat.not_lt_zero _ k.2))
      (fun k ↦ False.elim (Nat.not_lt_zero _ k.2))
  refine diam_eq_three_of_ediam_bounds (fun x y ↦ ?_)
    (u₀ := Sum.inr ⟨1, ⟨0, by decide⟩⟩) (v₀ := Sum.inl 3)
    (by simp) (by simp [attachPendants_adj_inr_inl]) ?_
  · rcases x with u | ⟨u, i⟩
    · exact (edist_trans _ (Sum.inl 0) _).trans
        ((add_le_add (hinl0 u) (edist_comm.trans_le (hany0 y))).trans (by decide))
    · rcases y with v | ⟨v, j⟩
      · exact (edist_trans _ (Sum.inl 0) _).trans
          ((add_le_add (hany0 _) (edist_comm.trans_le (hinl0 v))).trans (by decide))
      · have huv : G.edist (Sum.inl u) (Sum.inl v) ≤ 1 := by
          rw [edist_le_one_iff_adj_or_eq]
          rcases hpend12 u i with rfl | rfl <;> rcases hpend12 v j with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl ((attachPendants_adj_inl_inl _ _ _ _).mpr (by decide))
          · exact Or.inl ((attachPendants_adj_inl_inl _ _ _ _).mpr (by decide))
          · exact Or.inr rfl
        have hx : G.edist (Sum.inr ⟨u, i⟩) (Sum.inl u) ≤ 1 :=
          edist_le_one_iff_adj_or_eq.mpr (Or.inl ((attachPendants_adj_inr_inl _ _ _ _).mpr rfl))
        have hy : G.edist (Sum.inl v) (Sum.inr ⟨v, j⟩) ≤ 1 :=
          edist_le_one_iff_adj_or_eq.mpr (Or.inl ((attachPendants_adj_inl_inr _ _ _ _).mpr rfl))
        exact (edist_trans _ (Sum.inl u) _).trans
          ((add_le_add hx ((edist_trans _ (Sum.inl v) _).trans (add_le_add huv hy))).trans
            (by decide))
  · ext z
    simp only [Set.mem_empty_iff_false, iff_false, mem_commonNeighbors]
    rintro ⟨h1, h2⟩
    rcases z with w | q
    · rw [attachPendants_adj_inr_inl] at h1
      subst h1
      rw [attachPendants_adj_inl_inl] at h2
      exact absurd h2 (by decide)
    · exact (attachPendants_adj_inr_inr _ _ _ _).mp h1

/-- The graph `bicyclicM1 0 1 1` is bicyclic of diameter `3`, `ZMod 3` has cardinality `3` and
contains a square element (`1 = 2 • 2`), yet `bicyclicM1 0 1 1` is not `(ZMod 3)`-vertex magic. -/
theorem prop_4_1_counterexample_zmod_three :
    (bicyclicM1 0 1 1).IsBicyclic ∧
      (bicyclicM1 0 1 1).diam = 3 ∧
      3 ≤ Fintype.card (ZMod 3) ∧
      HasGroupSquare (ZMod 3) ∧
      ¬ (bicyclicM1 0 1 1).IsVertexMagic (ZMod 3) := by
  refine ⟨(m1Core.isBicyclic_attachPendants_iff _).mpr isBicyclic_m1Core,
    diam_bicyclicM1_zero_one_one, by decide,
    hasGroupSquare_iff.mpr ⟨1, isGroupSquare_iff.mpr ⟨by decide, 2, by decide⟩⟩,
    fun hMagic ↦ ?_⟩
  obtain ⟨_, _, _, h, _, h3h⟩ :=
    (prop_4_1_bicyclicM1_isVertexMagic_iff (by decide) (Or.inl (by decide))).mp hMagic
  exact (by decide : ∀ x : ZMod 3, 3 • x = 0) h |> h3h

/-- For any finite additive abelian group `A` with `3 ≤ Fintype.card A` and
`p₂ ≠ 0 ∨ (p₁ ≠ 0 ∧ p₃ ≠ 0)`, `bicyclicM2 p₁ p₂ p₃` is `A`-vertex magic if and only if
`p₁ = 0`, `2 ≤ p₂`, `p₃ = 0`, and `A` contains a square element. -/
theorem prop_4_2_bicyclicM2_isVertexMagic_iff {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : 3 ≤ Fintype.card A) {p₁ p₂ p₃ : ℕ} (hp : p₂ ≠ 0 ∨ (p₁ ≠ 0 ∧ p₃ ≠ 0)) :
    (bicyclicM2 p₁ p₂ p₃).IsVertexMagic A ↔
      p₁ = 0 ∧ 2 ≤ p₂ ∧ p₃ = 0 ∧ HasGroupSquare A := by
  refine ⟨fun hMagic ↦ ?_, fun ⟨hp₁, hp₂, hp₃, hsq⟩ ↦ ?_⟩
  · obtain ⟨ℓ, g, hℓ⟩ := isVertexMagic_iff.mp hMagic
    obtain ⟨hne, hsum⟩ := isVertexMagicLabeling_iff.mp hℓ
    have hp₁ : p₁ = 0 := count_eq_zero_of_nb2 hℓ 3 0 2 rfl (by decide) (by decide)
    have hp₃ : p₃ = 0 := count_eq_zero_of_nb2 hℓ 3 2 0 rfl (by decide) (by decide)
    have hp₂_ne0 : p₂ ≠ 0 := by omega
    have hg0 : g ≠ 0 := magicConstant_ne_zero_of_count_ne_zero hℓ (w := 1) hp₂_ne0
    have hw3 := inl_eq_2 hℓ 3 0 2 rfl (by decide) (by decide)
    have hp₂_ne1 : p₂ ≠ 1 := by
      intro hp₂1
      subst hp₂1
      have h1 := hsum (Sum.inl 1)
      rw [neighborSum_attachPendants_inl,
        nbSum_eq_2 (fun u ↦ ℓ (Sum.inl u)) 0 2 (by decide) (by decide), hw3] at h1
      have hpsum : ∑ i : Fin (![p₁, 1, p₃, 0] 1), ℓ (Sum.inr ⟨1, i⟩) = 0 :=
        add_left_cancel (h1.trans (add_zero g).symm)
      change ∑ i : Fin 1, ℓ (Sum.inr ⟨1, i⟩) = 0 at hpsum
      rw [Fin.sum_univ_one] at hpsum
      exact hne (Sum.inr ⟨1, ⟨0, Nat.zero_lt_one⟩⟩) hpsum
    have hw0 := inl_eq_3 hℓ 0 1 2 3 hp₁ (by decide) (by decide) (by decide)
    have hw2 := inl_eq_3 hℓ 2 0 1 3 hp₃ (by decide) (by decide) (by decide)
    have hf02 : ℓ (Sum.inl 0) = ℓ (Sum.inl 2) := by
      calc ℓ (Sum.inl 0)
          = (ℓ (Sum.inl 0) + (ℓ (Sum.inl 1) + ℓ (Sum.inl 3))) -
              (ℓ (Sum.inl 1) + ℓ (Sum.inl 3)) := by abel
        _ = (ℓ (Sum.inl 1) + (ℓ (Sum.inl 2) + ℓ (Sum.inl 3))) -
              (ℓ (Sum.inl 1) + ℓ (Sum.inl 3)) := by rw [hw2, hw0]
        _ = ℓ (Sum.inl 2) := by abel
    have hg_sq : g = 2 • ℓ (Sum.inl 0) := by
      rw [← hf02, ← two_nsmul] at hw3
      exact hw3.symm
    exact ⟨hp₁, by omega, hp₃,
      hasGroupSquare_iff.mpr ⟨g, isGroupSquare_iff.mpr ⟨hg0, ℓ (Sum.inl 0), hg_sq⟩⟩⟩
  · subst hp₁; subst hp₃
    obtain ⟨g, hgsq⟩ := hasGroupSquare_iff.mp hsq
    obtain ⟨hg0, h, hg2h⟩ := isGroupSquare_iff.mp hgsq
    have hh0 : h ≠ 0 := ne_zero_of_two_nsmul_ne_zero (hg2h ▸ hg0)
    let f : Fin 4 → A := ![h, g, h, -h]
    let s : Fin 4 → A := ![0, 0, 0, 0]
    refine isVertexMagic_attachPendants_of_sums f s g
      (fin4_all hh0 hg0 hh0 (neg_ne_zero.mpr hh0))
      (fin4_all (fun hc ↦ absurd rfl hc) (fun _ ↦ rfl)
        (fun hc ↦ absurd rfl hc) (fun hc ↦ absurd rfl hc))
      (fin4_all (Or.inl ⟨rfl, rfl⟩)
        (Or.inr (lemma_2_4_exists_nonzero_sum_of_two_le hA 0 hp₂))
        (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
      (fin4_all ?_ ?_ ?_ ?_)
    · rw [nbSum_eq_3 f 1 2 3 (by decide) (by decide) (by decide)]; simp [f, s]
    · rw [nbSum_eq_2 f 0 2 (by decide) (by decide)]; simp [f, s, hg2h, two_nsmul]
    · rw [nbSum_eq_3 f 0 1 3 (by decide) (by decide) (by decide)]; simp [f, s]
    · rw [nbSum_eq_2 f 0 2 (by decide) (by decide)]; simp [f, s, hg2h, two_nsmul]

/-- For any additive abelian group `A` and any `p₁, p₂, p₃ : ℕ`, `bicyclicM3 p₁ p₂ p₃` is not
`A`-vertex magic. -/
theorem prop_4_3_bicyclicM3_not_isVertexMagic {A : Type*} [AddCommGroup A] (p₁ p₂ p₃ : ℕ) :
    ¬ (bicyclicM3 p₁ p₂ p₃).IsVertexMagic A := by
  intro hMagic
  obtain ⟨ℓ, g, hℓ⟩ := isVertexMagic_iff.mp hMagic
  have hp₃ : p₃ = 0 := count_eq_zero_of_nb2 hℓ 3 2 4 rfl (by decide) (by decide)
  have hw4 := inl_eq_2 hℓ 4 0 3 rfl (by decide) (by decide)
  have hw2 := inl_eq_3 hℓ 2 0 1 3 hp₃ (by decide) (by decide) (by decide)
  refine (isVertexMagicLabeling_iff.mp hℓ).1 (Sum.inl 1) ?_
  calc ℓ (Sum.inl 1)
      = (ℓ (Sum.inl 0) + (ℓ (Sum.inl 1) + ℓ (Sum.inl 3))) -
          (ℓ (Sum.inl 0) + ℓ (Sum.inl 3)) := by abel
    _ = g - g := by rw [hw2, hw4]
    _ = 0 := sub_self g

/-- For any additive abelian group `A`, `bicyclicM4 p₁ p₂` is `A`-vertex magic if and only if
`p₁ = 0`, `p₂ = 0`, and there exist `g, h : A` such that `h ≠ 0`, `g ≠ h`, `g ≠ 2 • h`,
`2 • g ≠ 2 • h`, and `3 • g = 3 • h`. -/
theorem prop_4_4_bicyclicM4_isVertexMagic_iff {A : Type*} [AddCommGroup A] (p₁ p₂ : ℕ) :
    (bicyclicM4 p₁ p₂).IsVertexMagic A ↔
      p₁ = 0 ∧ p₂ = 0 ∧
        ∃ g h : A, h ≠ 0 ∧ g ≠ h ∧ g ≠ 2 • h ∧ 2 • g ≠ 2 • h ∧ 3 • g = 3 • h := by
  refine ⟨fun hMagic ↦ ?_, fun ⟨hp₁, hp₂, g, h, hh0, hgh, hg2h, h2g2h, h3g3h⟩ ↦ ?_⟩
  · obtain ⟨ℓ, g, hℓ⟩ := isVertexMagic_iff.mp hMagic
    have hne := (isVertexMagicLabeling_iff.mp hℓ).1
    have hp₁ : p₁ = 0 := count_eq_zero_of_nb2 hℓ 4 0 5 rfl (by decide) (by decide)
    have hp₂ : p₂ = 0 := count_eq_zero_of_nb2 hℓ 2 1 3 rfl (by decide) (by decide)
    have hw2 := inl_eq_2 hℓ 2 1 3 rfl (by decide) (by decide)
    have hw3 := inl_eq_2 hℓ 3 1 2 rfl (by decide) (by decide)
    have hw4 := inl_eq_2 hℓ 4 0 5 rfl (by decide) (by decide)
    have hw5 := inl_eq_2 hℓ 5 0 4 rfl (by decide) (by decide)
    have hw1 := inl_eq_3 hℓ 1 0 2 3 hp₂ (by decide) (by decide) (by decide)
    have hw0 := inl_eq_3 hℓ 0 1 4 5 hp₁ (by decide) (by decide) (by decide)
    have hf2 : ℓ (Sum.inl 2) = g - ℓ (Sum.inl 1) := eq_sub_of_add_eq' hw3
    have hf3 : ℓ (Sum.inl 3) = g - ℓ (Sum.inl 1) := eq_sub_of_add_eq' hw2
    have hf0 : ℓ (Sum.inl 0) = 2 • ℓ (Sum.inl 1) - g := by
      rw [hf2, hf3] at hw1
      calc ℓ (Sum.inl 0)
          = (ℓ (Sum.inl 0) + (g - ℓ (Sum.inl 1) + (g - ℓ (Sum.inl 1)))) -
              (g - ℓ (Sum.inl 1) + (g - ℓ (Sum.inl 1))) := by abel
        _ = g - (g - ℓ (Sum.inl 1) + (g - ℓ (Sum.inl 1))) := by rw [hw1]
        _ = 2 • ℓ (Sum.inl 1) - g := by abel
    have hf4 : ℓ (Sum.inl 4) = 2 • g - 2 • ℓ (Sum.inl 1) := by
      rw [eq_sub_of_add_eq' hw5, hf0]; abel
    have hf5 : ℓ (Sum.inl 5) = 2 • g - 2 • ℓ (Sum.inl 1) := by
      rw [eq_sub_of_add_eq' hw4, hf0]; abel
    have h3 : 3 • g = 3 • ℓ (Sum.inl 1) := by
      rw [hf4, hf5] at hw0
      apply eq_of_sub_eq_zero
      calc 3 • g - 3 • ℓ (Sum.inl 1)
          = (ℓ (Sum.inl 1) +
              (2 • g - 2 • ℓ (Sum.inl 1) + (2 • g - 2 • ℓ (Sum.inl 1)))) - g := by abel
        _ = g - g := by rw [hw0]
        _ = 0 := sub_self g
    refine ⟨hp₁, hp₂, g, ℓ (Sum.inl 1), hne (Sum.inl 1),
      fun hgh ↦ hne (Sum.inl 2) (by rw [hf2, hgh, sub_self]),
      fun hg2 ↦ hne (Sum.inl 0) (by rw [hf0, hg2, sub_self]),
      fun h2g ↦ hne (Sum.inl 4) (by rw [hf4, h2g, sub_self]), h3⟩
  · subst hp₁; subst hp₂
    let f : Fin 6 → A := ![2 • h - g, h, g - h, g - h, 2 • g - 2 • h, 2 • g - 2 • h]
    refine isVertexMagic_attachPendants_of_zero
      (fin6_all rfl rfl rfl rfl rfl rfl) f g
      (fin6_all (sub_ne_zero.mpr hg2h.symm) hh0 (sub_ne_zero.mpr hgh) (sub_ne_zero.mpr hgh)
        (sub_ne_zero.mpr h2g2h) (sub_ne_zero.mpr h2g2h))
      (fin6_all ?_ ?_ ?_ ?_ ?_ ?_)
    · rw [nbSum_eq_3 f 1 4 5 (by decide) (by decide) (by decide)]
      simp only [f, Matrix.cons_val_one, Matrix.cons_val]
      calc h + (2 • g - 2 • h + (2 • g - 2 • h))
          = g + (3 • g - 3 • h) := by abel
        _ = g := by rw [h3g3h, sub_self, add_zero]
    · rw [nbSum_eq_3 f 0 2 3 (by decide) (by decide) (by decide)]; simp [f]; abel
    · rw [nbSum_eq_2 f 1 3 (by decide) (by decide)]; simp [f]
    · rw [nbSum_eq_2 f 1 2 (by decide) (by decide)]; simp [f]
    · rw [nbSum_eq_2 f 0 5 (by decide) (by decide)]; simp [f]; abel
    · rw [nbSum_eq_2 f 0 4 (by decide) (by decide)]; simp [f]; abel

private lemma isBicyclic_m4Core : m4Core.IsBicyclic := by
  rw [isBicyclic_iff]
  refine ⟨connected_of_forall_reachable_zero (fin6_all (Reachable.refl _)
    (Adj.reachable (by decide))
    ((Adj.reachable (v := 1) (by decide)).trans (Adj.reachable (by decide)))
    ((Adj.reachable (v := 1) (by decide)).trans (Adj.reachable (by decide)))
    (Adj.reachable (by decide)) (Adj.reachable (by decide))), by decide⟩

private lemma diam_m4Core : m4Core.diam = 3 := by
  have h01 : m4Core.edist 0 1 ≤ 1 := edist_le_one_iff_adj_or_eq.mpr (Or.inl (by decide))
  have hnear : ∀ u : Fin 6, m4Core.edist u 0 ≤ 1 ∨ m4Core.edist u 1 ≤ 1 :=
    fin6_all (Or.inl (edist_le_one_iff_adj_or_eq.mpr (Or.inr rfl)))
      (Or.inr (edist_le_one_iff_adj_or_eq.mpr (Or.inr rfl)))
      (Or.inr (edist_le_one_iff_adj_or_eq.mpr (Or.inl (by decide))))
      (Or.inr (edist_le_one_iff_adj_or_eq.mpr (Or.inl (by decide))))
      (Or.inl (edist_le_one_iff_adj_or_eq.mpr (Or.inl (by decide))))
      (Or.inl (edist_le_one_iff_adj_or_eq.mpr (Or.inl (by decide))))
  refine diam_eq_three_of_ediam_bounds (fun u v ↦ ?_) (u₀ := 2) (v₀ := 4)
    (by decide) (by decide) ?_
  · rcases hnear u with hu0 | hu1 <;> rcases hnear v with hv0 | hv1
    · exact (edist_trans u 0 v).trans
        ((add_le_add hu0 (edist_comm.trans_le hv0)).trans (by decide))
    · exact (edist_trans u 0 v).trans
        ((add_le_add hu0 ((edist_trans 0 1 v).trans
          (add_le_add h01 (edist_comm.trans_le hv1)))).trans (by decide))
    · exact (edist_trans u 1 v).trans
        ((add_le_add hu1 ((edist_trans 1 0 v).trans
          (add_le_add (edist_comm.trans_le h01) (edist_comm.trans_le hv0)))).trans (by decide))
    · exact (edist_trans u 1 v).trans
        ((add_le_add hu1 (edist_comm.trans_le hv1)).trans (by decide))
  · ext z
    simp only [Set.mem_empty_iff_false, iff_false, mem_commonNeighbors]
    fin_cases z <;> decide

/-- The graph `bicyclicM4 0 0` is bicyclic of diameter `3`, `ZMod 3` has cardinality `3`, and
`bicyclicM4 0 0` is `(ZMod 3)`-vertex magic (with magic constant `g = 0` and `h = 1`), yet no
nonzero `g, h : ZMod 3` satisfy `g ≠ h` and `g ≠ 2 • h`. -/
theorem prop_4_4_counterexample_zmod_three :
    (bicyclicM4 0 0).IsBicyclic ∧
      (bicyclicM4 0 0).diam = 3 ∧
      3 ≤ Fintype.card (ZMod 3) ∧
      (bicyclicM4 0 0).IsVertexMagic (ZMod 3) ∧
      ¬ ∃ g h : ZMod 3,
        g ≠ 0 ∧ h ≠ 0 ∧ g ≠ h ∧ g ≠ 2 • h ∧ 2 • g ≠ 2 • h ∧ 3 • g = 3 • h := by
  refine ⟨(m4Core.isBicyclic_attachPendants_iff _).mpr isBicyclic_m4Core,
    (iso_diam_eq (attachPendantsIsoOfZero (fin6_all rfl rfl rfl rfl rfl rfl))).trans diam_m4Core,
    by decide, (prop_4_4_bicyclicM4_isVertexMagic_iff 0 0).mpr ⟨rfl, rfl, 0, 1, by decide⟩,
    by decide⟩

/-- For any finite additive abelian group `A` with `3 ≤ Fintype.card A` and `p₁ ≠ 0 ∨ p₂ ≠ 0`,
`bicyclicM5 p₁ p₂` is `A`-vertex magic if and only if `p₁ ≠ 0`, `p₂ ≠ 0`, and `A` contains a
square element. -/
theorem prop_4_5_bicyclicM5_isVertexMagic_iff {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : 3 ≤ Fintype.card A) {p₁ p₂ : ℕ} (hp : p₁ ≠ 0 ∨ p₂ ≠ 0) :
    (bicyclicM5 p₁ p₂).IsVertexMagic A ↔
      p₁ ≠ 0 ∧ p₂ ≠ 0 ∧ HasGroupSquare A := by
  refine ⟨fun hMagic ↦ ?_, fun ⟨hp₁, hp₂, hsq⟩ ↦ ?_⟩
  · obtain ⟨ℓ, g, hℓ⟩ := isVertexMagic_iff.mp hMagic
    have hp₁ : p₁ ≠ 0 := fun hz₁ ↦
      hp.resolve_left (not_not.mpr hz₁)
        (count_eq_zero_of_nb2 hℓ 0 1 4 hz₁ (by decide) (by decide))
    have hp₂ : p₂ ≠ 0 := fun hz₂ ↦
      hp₁ (count_eq_zero_of_nb2 hℓ 1 0 2 hz₂ (by decide) (by decide))
    have hf0 : ℓ (Sum.inl 0) = g := apply_inl_eq_of_count_ne_zero hℓ (w := 0) hp₁
    have hf1 : ℓ (Sum.inl 1) = g := apply_inl_eq_of_count_ne_zero hℓ (w := 1) hp₂
    have hg0 : g ≠ 0 := magicConstant_ne_zero_of_count_ne_zero hℓ (w := 0) hp₁
    have hw2 := inl_eq_3 hℓ 2 1 3 4 rfl (by decide) (by decide) (by decide)
    have hw4 := inl_eq_3 hℓ 4 0 2 3 rfl (by decide) (by decide) (by decide)
    have hw3 := inl_eq_2 hℓ 3 2 4 rfl (by decide) (by decide)
    have hf4 : ℓ (Sum.inl 4) = -ℓ (Sum.inl 3) := by
      rw [hf1] at hw2
      exact eq_neg_of_add_eq_zero_right (add_left_cancel (hw2.trans (add_zero g).symm))
    have hf2 : ℓ (Sum.inl 2) = -ℓ (Sum.inl 3) := by
      rw [hf0] at hw4
      exact eq_neg_of_add_eq_zero_left (add_left_cancel (hw4.trans (add_zero g).symm))
    have hg_sq : g = 2 • (-ℓ (Sum.inl 3)) := by
      rw [hf2, hf4, ← two_nsmul] at hw3
      exact hw3.symm
    exact ⟨hp₁, hp₂,
      hasGroupSquare_iff.mpr ⟨g, isGroupSquare_iff.mpr ⟨hg0, -ℓ (Sum.inl 3), hg_sq⟩⟩⟩
  · obtain ⟨g, hgsq⟩ := hasGroupSquare_iff.mp hsq
    obtain ⟨hg0, h, hg2h⟩ := isGroupSquare_iff.mp hgsq
    have hh0 : h ≠ 0 := ne_zero_of_two_nsmul_ne_zero (hg2h ▸ hg0)
    have hnh0 : -h ≠ 0 := neg_ne_zero.mpr hh0
    let f : Fin 5 → A := ![g, g, h, -h, h]
    let s : Fin 5 → A := ![-h, -h, 0, 0, 0]
    refine isVertexMagic_attachPendants_of_sums f s g
      (fin5_all hg0 hg0 hh0 hnh0 hh0)
      (fin5_all (fun _ ↦ rfl) (fun _ ↦ rfl) (fun hc ↦ absurd rfl hc)
        (fun hc ↦ absurd rfl hc) (fun hc ↦ absurd rfl hc))
      (fin5_all
        (Or.inr (lemma_2_4_exists_nonzero_sum_of_one_le hA hnh0 (Nat.one_le_iff_ne_zero.mpr hp₁)))
        (Or.inr (lemma_2_4_exists_nonzero_sum_of_one_le hA hnh0 (Nat.one_le_iff_ne_zero.mpr hp₂)))
        (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
      (fin5_all ?_ ?_ ?_ ?_ ?_)
    · rw [nbSum_eq_2 f 1 4 (by decide) (by decide)]; simp [f, s]
    · rw [nbSum_eq_2 f 0 2 (by decide) (by decide)]; simp [f, s]
    · rw [nbSum_eq_3 f 1 3 4 (by decide) (by decide) (by decide)]; simp [f, s]
    · rw [nbSum_eq_2 f 2 4 (by decide) (by decide)]; simp [f, s, hg2h, two_nsmul]
    · rw [nbSum_eq_3 f 0 2 3 (by decide) (by decide) (by decide)]; simp [f, s]

/-- The Klein four-group `ZMod 2 × ZMod 2` contains no square element. -/
theorem not_hasGroupSquare_zmod_two_prod : ¬ HasGroupSquare (ZMod 2 × ZMod 2) := by
  intro hsq
  obtain ⟨g, hgsq⟩ := hasGroupSquare_iff.mp hsq
  obtain ⟨hg0, h, rfl⟩ := isGroupSquare_iff.mp hgsq
  exact hg0 ((by decide : ∀ x : ZMod 2 × ZMod 2, 2 • x = 0) h)

/-- For any `p₁, p₂, p₃ : ℕ`, `bicyclicM1 p₁ p₂ p₃` is not group vertex magic. -/
theorem cor_4_6_bicyclicM1_not_isGroupVertexMagic (p₁ p₂ p₃ : ℕ) :
    ¬ (bicyclicM1 p₁ p₂ p₃).IsGroupVertexMagic := by
  intro hG
  by_cases hp : p₂ ≠ 0 ∨ p₃ ≠ 0
  · obtain ⟨_, _, _, h, h2h, _⟩ :=
      (prop_4_1_bicyclicM1_isVertexMagic_iff (A := ZMod 2 × ZMod 2) (by decide) hp).mp
        (hG.isVertexMagic (ZMod 2 × ZMod 2))
    exact not_hasGroupSquare_zmod_two_prod
      (hasGroupSquare_iff.mpr ⟨2 • h, isGroupSquare_iff.mpr ⟨h2h, h, rfl⟩⟩)
  · push Not at hp
    rcases hp with ⟨rfl, rfl⟩
    obtain ⟨ℓ, g, hℓ⟩ := isVertexMagic_iff.mp (hG.isVertexMagic (ZMod 3))
    have hp₁ : p₁ = 0 := count_eq_zero_of_nb2 hℓ 3 0 4 rfl (by decide) (by decide)
    subst hp₁
    have hw0 := inl_eq_4 hℓ 0 1 2 3 4 rfl (by decide) (by decide) (by decide) (by decide)
    have hw1 := inl_eq_2 hℓ 1 0 2 rfl (by decide) (by decide)
    have hw2 := inl_eq_2 hℓ 2 0 1 rfl (by decide) (by decide)
    have hw3 := inl_eq_2 hℓ 3 0 4 rfl (by decide) (by decide)
    have hw4 := inl_eq_2 hℓ 4 0 3 rfl (by decide) (by decide)
    have h4f0 : 4 • ℓ (Sum.inl 0) = 3 • g := by
      apply eq_of_sub_eq_zero
      calc 4 • ℓ (Sum.inl 0) - 3 • g
          = (ℓ (Sum.inl 0) + ℓ (Sum.inl 2)) + (ℓ (Sum.inl 0) + ℓ (Sum.inl 1)) +
              (ℓ (Sum.inl 0) + ℓ (Sum.inl 4)) + (ℓ (Sum.inl 0) + ℓ (Sum.inl 3)) -
              (ℓ (Sum.inl 1) + (ℓ (Sum.inl 2) + (ℓ (Sum.inl 3) + ℓ (Sum.inl 4)))) -
              3 • g := by abel
        _ = (g + g + g + g) - g - 3 • g := by rw [hw1, hw2, hw3, hw4, hw0]
        _ = 0 := by abel
    have hf0 : ℓ (Sum.inl 0) = 0 :=
      (by decide : ∀ x y : ZMod 3, 4 • x = 3 • y → x = 0) _ _ h4f0
    exact (isVertexMagicLabeling_iff.mp hℓ).1 (Sum.inl 0) hf0

/-- For any `p₁, p₂, p₃ : ℕ`, `bicyclicM2 p₁ p₂ p₃` is not group vertex magic. -/
theorem cor_4_6_bicyclicM2_not_isGroupVertexMagic (p₁ p₂ p₃ : ℕ) :
    ¬ (bicyclicM2 p₁ p₂ p₃).IsGroupVertexMagic := by
  intro hG
  by_cases hp : p₂ ≠ 0 ∨ (p₁ ≠ 0 ∧ p₃ ≠ 0)
  · obtain ⟨_, _, _, hsq⟩ :=
      (prop_4_2_bicyclicM2_isVertexMagic_iff (A := ZMod 2 × ZMod 2) (by decide) hp).mp
        (hG.isVertexMagic (ZMod 2 × ZMod 2))
    exact not_hasGroupSquare_zmod_two_prod hsq
  · push Not at hp
    obtain ⟨rfl, _⟩ := hp
    obtain ⟨ℓ, g, hℓ⟩ := isVertexMagic_iff.mp (hG.isVertexMagic (ZMod 2))
    have hp₁ : p₁ = 0 := count_eq_zero_of_nb2 hℓ 3 0 2 rfl (by decide) (by decide)
    have hp₃ : p₃ = 0 := count_eq_zero_of_nb2 hℓ 3 2 0 rfl (by decide) (by decide)
    subst hp₁; subst hp₃
    have hpar := isVertexMagic_zmod_two_iff.mp (hG.isVertexMagic (ZMod 2))
      (Sum.inl 0) (Sum.inl 3)
    rw [m2Core.degree_attachPendants_inl _ 0, m2Core.degree_attachPendants_inl _ 3] at hpar
    exact absurd hpar (by decide)

/-- For any `p₁, p₂ : ℕ`, `bicyclicM4 p₁ p₂` is not group vertex magic. -/
theorem cor_4_6_bicyclicM4_not_isGroupVertexMagic (p₁ p₂ : ℕ) :
    ¬ (bicyclicM4 p₁ p₂).IsGroupVertexMagic := by
  intro hG
  obtain ⟨_, _, g, h, _, _, _, h2g2h, _⟩ :=
    (prop_4_4_bicyclicM4_isVertexMagic_iff (A := ZMod 2 × ZMod 2) p₁ p₂).mp
      (hG.isVertexMagic (ZMod 2 × ZMod 2))
  exact h2g2h ((by decide : ∀ x y : ZMod 2 × ZMod 2, 2 • x = 2 • y) g h)

/-- For any `p₁, p₂ : ℕ`, `bicyclicM5 p₁ p₂` is not group vertex magic. -/
theorem cor_4_6_bicyclicM5_not_isGroupVertexMagic (p₁ p₂ : ℕ) :
    ¬ (bicyclicM5 p₁ p₂).IsGroupVertexMagic := by
  intro hG
  by_cases hp : p₁ ≠ 0 ∨ p₂ ≠ 0
  · obtain ⟨_, _, hsq⟩ :=
      (prop_4_5_bicyclicM5_isVertexMagic_iff (A := ZMod 2 × ZMod 2) (by decide) hp).mp
        (hG.isVertexMagic (ZMod 2 × ZMod 2))
    exact not_hasGroupSquare_zmod_two_prod hsq
  · push Not at hp
    rcases hp with ⟨rfl, rfl⟩
    have hpar := isVertexMagic_zmod_two_iff.mp (hG.isVertexMagic (ZMod 2))
      (Sum.inl 2) (Sum.inl 3)
    rw [m5Core.degree_attachPendants_inl _ 2, m5Core.degree_attachPendants_inl _ 3] at hpar
    exact absurd hpar (by decide)

/-! ### 3. Bicyclic Families `M_6`–`M_{10}`, `M_{12}`, and `M_{14}` -/

/-- For any additive abelian group `A` and any `p₁, p₂ : ℕ`, `bicyclicM6 p₁ p₂` is not
`A`-vertex magic. -/
theorem prop_4_7_bicyclicM6_not_isVertexMagic {A : Type*} [AddCommGroup A] (p₁ p₂ : ℕ) :
    ¬ (bicyclicM6 p₁ p₂).IsVertexMagic A := by
  intro hMagic
  obtain ⟨ℓ, g, hℓ⟩ := isVertexMagic_iff.mp hMagic
  have hp₁ : p₁ = 0 := count_eq_zero_of_nb2 hℓ 3 0 2 rfl (by decide) (by decide)
  have hp₂ : p₂ = 0 := count_eq_zero_of_nb2 hℓ 2 1 3 rfl (by decide) (by decide)
  subst hp₁; subst hp₂
  have hm6 : m6Core.IsVertexMagic A :=
    ((attachPendantsIsoOfZero (fin6_all rfl rfl rfl rfl rfl rfl)).isVertexMagic_iff).mp hMagic
  exact lemma_2_3_not_isVertexMagic (G := m6Core) (u := 0) (v := 2) (by decide) (by decide) hm6

/-- For any additive abelian group `A` and any `p₁, p₂ : ℕ`, `bicyclicM7 p₁ p₂` is not
`A`-vertex magic. -/
theorem prop_4_7_bicyclicM7_not_isVertexMagic {A : Type*} [AddCommGroup A] (p₁ p₂ : ℕ) :
    ¬ (bicyclicM7 p₁ p₂).IsVertexMagic A := by
  intro hMagic
  obtain ⟨ℓ, g, hℓ⟩ := isVertexMagic_iff.mp hMagic
  have hp₁ : p₁ = 0 := count_eq_zero_of_nb2 hℓ 5 0 6 rfl (by decide) (by decide)
  have hp₂ : p₂ = 0 := count_eq_zero_of_nb2 hℓ 6 1 5 rfl (by decide) (by decide)
  subst hp₁; subst hp₂
  have hm7 : m7Core.IsVertexMagic A :=
    ((attachPendantsIsoOfZero (fin7_all rfl rfl rfl rfl rfl rfl rfl)).isVertexMagic_iff).mp hMagic
  exact lemma_2_3_not_isVertexMagic (G := m7Core) (u := 0) (v := 6) (by decide) (by decide) hm7

/-- For any additive abelian group `A` and any `p₁, p₂ : ℕ`, `bicyclicM8 p₁ p₂` is not
`A`-vertex magic. -/
theorem prop_4_7_bicyclicM8_not_isVertexMagic {A : Type*} [AddCommGroup A] (p₁ p₂ : ℕ) :
    ¬ (bicyclicM8 p₁ p₂).IsVertexMagic A := by
  intro hMagic
  obtain ⟨ℓ, g, hℓ⟩ := isVertexMagic_iff.mp hMagic
  have hp₁ : p₁ = 0 := count_eq_zero_of_nb2 hℓ 3 0 2 rfl (by decide) (by decide)
  have hp₂ : p₂ = 0 := count_eq_zero_of_nb2 hℓ 2 1 3 rfl (by decide) (by decide)
  subst hp₁; subst hp₂
  have hm8 : m8Core.IsVertexMagic A :=
    ((attachPendantsIsoOfZero (fin5_all rfl rfl rfl rfl rfl)).isVertexMagic_iff).mp hMagic
  exact lemma_2_3_not_isVertexMagic (G := m8Core) (u := 0) (v := 2) (by decide) (by decide) hm8

/-- For any finite additive abelian group `A` with `3 ≤ Fintype.card A` and `1 ≤ p₂`,
`bicyclicM9 p₁ p₂` is `A`-vertex magic if and only if `p₁ = 0` and there exist distinct nonzero
`g, h : A` such that `4 • (g - h) = 0`. -/
theorem prop_4_8_bicyclicM9_isVertexMagic_iff {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : 3 ≤ Fintype.card A) {p₁ p₂ : ℕ} (hp₂ : 1 ≤ p₂) :
    (bicyclicM9 p₁ p₂).IsVertexMagic A ↔
      p₁ = 0 ∧ ∃ g h : A, g ≠ 0 ∧ h ≠ 0 ∧ g ≠ h ∧ 4 • (g - h) = 0 := by
  have hp₂_ne : p₂ ≠ 0 := by omega
  refine ⟨fun hMagic ↦ ?_, fun ⟨hp₁, g, h, hg0, hh0, hgh, h4⟩ ↦ ?_⟩
  · obtain ⟨ℓ, g, hℓ⟩ := isVertexMagic_iff.mp hMagic
    have hne := (isVertexMagicLabeling_iff.mp hℓ).1
    have hp₁ : p₁ = 0 := count_eq_zero_of_nb2 hℓ 4 0 5 rfl (by decide) (by decide)
    have hf1 : ℓ (Sum.inl 1) = g := apply_inl_eq_of_count_ne_zero hℓ (w := 1) hp₂_ne
    have hg0 : g ≠ 0 := magicConstant_ne_zero_of_count_ne_zero hℓ (w := 1) hp₂_ne
    have hw2 := inl_eq_2 hℓ 2 0 3 rfl (by decide) (by decide)
    have hw3 := inl_eq_2 hℓ 3 0 2 rfl (by decide) (by decide)
    have hw4 := inl_eq_2 hℓ 4 0 5 rfl (by decide) (by decide)
    have hw5 := inl_eq_2 hℓ 5 0 4 rfl (by decide) (by decide)
    have hw0 := inl_eq_5 hℓ 0 1 2 3 4 5 hp₁ (by decide) (by decide) (by decide) (by decide)
      (by decide)
    have hf2 : ℓ (Sum.inl 2) = g - ℓ (Sum.inl 0) := eq_sub_of_add_eq' hw3
    have hf3 : ℓ (Sum.inl 3) = g - ℓ (Sum.inl 0) := eq_sub_of_add_eq' hw2
    have hf4 : ℓ (Sum.inl 4) = g - ℓ (Sum.inl 0) := eq_sub_of_add_eq' hw5
    have hf5 : ℓ (Sum.inl 5) = g - ℓ (Sum.inl 0) := eq_sub_of_add_eq' hw4
    have h4eq : 4 • (g - ℓ (Sum.inl 0)) = 0 := by
      rw [hf1, hf2, hf3, hf4, hf5] at hw0
      calc 4 • (g - ℓ (Sum.inl 0))
          = (g + (g - ℓ (Sum.inl 0) + (g - ℓ (Sum.inl 0) +
              (g - ℓ (Sum.inl 0) + (g - ℓ (Sum.inl 0)))))) - g := by abel
        _ = g - g := by rw [hw0]
        _ = 0 := sub_self g
    exact ⟨hp₁, g, ℓ (Sum.inl 0), hg0, hne (Sum.inl 0),
      fun hgf0 ↦ hne (Sum.inl 2) (by rw [hf2, hgf0, sub_self]), h4eq⟩
  · subst hp₁
    have hgh_ne : g - h ≠ 0 := sub_ne_zero.mpr hgh
    let f : Fin 6 → A := ![h, g, g - h, g - h, g - h, g - h]
    let s : Fin 6 → A := ![0, g - h, 0, 0, 0, 0]
    refine isVertexMagic_attachPendants_of_sums f s g
      (fin6_all hh0 hg0 hgh_ne hgh_ne hgh_ne hgh_ne)
      (fin6_all (fun hc ↦ absurd rfl hc) (fun _ ↦ rfl) (fun hc ↦ absurd rfl hc)
        (fun hc ↦ absurd rfl hc) (fun hc ↦ absurd rfl hc) (fun hc ↦ absurd rfl hc))
      (fin6_all (Or.inl ⟨rfl, rfl⟩)
        (Or.inr (lemma_2_4_exists_nonzero_sum_of_one_le hA hgh_ne hp₂))
        (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
      (fin6_all ?_ ?_ ?_ ?_ ?_ ?_)
    · rw [nbSum_eq_5 f 1 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp only [f, s, Matrix.cons_val, Matrix.cons_val_zero, add_zero]
      calc g + (g - h + (g - h + (g - h + (g - h)))) = g + 4 • (g - h) := by abel
        _ = g := by rw [h4, add_zero]
    · rw [nbSum_eq_1 f 0 (by decide)]; simp [f, s]
    · rw [nbSum_eq_2 f 0 3 (by decide) (by decide)]; simp [f, s]
    · rw [nbSum_eq_2 f 0 2 (by decide) (by decide)]; simp [f, s]
    · rw [nbSum_eq_2 f 0 5 (by decide) (by decide)]; simp [f, s]
    · rw [nbSum_eq_2 f 0 4 (by decide) (by decide)]; simp [f, s]

/-- For any finite additive abelian group `A`, `bicyclicM10 p₁ p₂` is `A`-vertex magic if and only
if `p₁ = 0`, `p₂ = 0`, and `Fintype.card A` is even. -/
theorem prop_4_9_bicyclicM10_isVertexMagic_iff {A : Type*} [AddCommGroup A] [Fintype A]
    (p₁ p₂ : ℕ) :
    (bicyclicM10 p₁ p₂).IsVertexMagic A ↔
      p₁ = 0 ∧ p₂ = 0 ∧ Even (Fintype.card A) := by
  refine ⟨fun hMagic ↦ ?_, fun ⟨hp₁, hp₂, hEven⟩ ↦ ?_⟩
  · obtain ⟨ℓ, g, hℓ⟩ := isVertexMagic_iff.mp hMagic
    have hp₁ : p₁ = 0 := count_eq_zero_of_nb2 hℓ 4 0 5 rfl (by decide) (by decide)
    have hp₂ : p₂ = 0 := count_eq_zero_of_nb2 hℓ 2 1 3 rfl (by decide) (by decide)
    have hw4 := inl_eq_2 hℓ 4 0 5 rfl (by decide) (by decide)
    have hw5 := inl_eq_2 hℓ 5 0 4 rfl (by decide) (by decide)
    have hw2 := inl_eq_2 hℓ 2 1 3 rfl (by decide) (by decide)
    have hw0 := inl_eq_4 hℓ 0 1 3 4 5 hp₁ (by decide) (by decide) (by decide) (by decide)
    have hf45 : ℓ (Sum.inl 5) = ℓ (Sum.inl 4) := add_left_cancel (hw4.trans hw5.symm)
    have h2f4 : 2 • ℓ (Sum.inl 4) = 0 := by
      rw [hf45] at hw0
      calc 2 • ℓ (Sum.inl 4)
          = (ℓ (Sum.inl 1) + (ℓ (Sum.inl 3) + (ℓ (Sum.inl 4) + ℓ (Sum.inl 4)))) -
              (ℓ (Sum.inl 1) + ℓ (Sum.inl 3)) := by abel
        _ = g - g := by rw [hw0, hw2]
        _ = 0 := sub_self g
    exact ⟨hp₁, hp₂, exists_isInvolution_iff_even_card.mp
      ⟨ℓ (Sum.inl 4), isInvolution_iff.mpr ⟨(isVertexMagicLabeling_iff.mp hℓ).1 _, h2f4⟩⟩⟩
  · subst hp₁; subst hp₂
    obtain ⟨h, hh⟩ := exists_isInvolution_iff_even_card.mpr hEven
    obtain ⟨hh0, h2h⟩ := isInvolution_iff.mp hh
    have h4h : 4 • h = 0 := by rw [show 4 = 2 * 2 from rfl, mul_nsmul, h2h, nsmul_zero]
    refine isVertexMagic_attachPendants_of_zero (fin6_all rfl rfl rfl rfl rfl rfl)
      (fun _ ↦ h) 0 (fun _ ↦ hh0) (fun w ↦ ?_)
    rw [neighborSum_const]
    exact fin6_all (P := fun w ↦ m10Core.degree w • h = 0) h4h h2h h2h h2h h2h h2h w

/-- For any additive abelian group `A` and `1 ≤ p₁`, `bicyclicM12 p₁ p₂` is `A`-vertex magic if
and only if `p₂ = 0`, `A` contains an involution `h`, and there exist nonzero `g₁, g₂ : A` such
that `g₁ + g₂ = h`. -/
theorem prop_4_10_bicyclicM12_isVertexMagic_iff {A : Type*} [AddCommGroup A] {p₁ p₂ : ℕ}
    (hp₁ : 1 ≤ p₁) :
    (bicyclicM12 p₁ p₂).IsVertexMagic A ↔
      p₂ = 0 ∧ ∃ h : A, IsInvolution h ∧ ∃ g₁ g₂ : A, g₁ ≠ 0 ∧ g₂ ≠ 0 ∧ g₁ + g₂ = h := by
  have hp₁_ne : p₁ ≠ 0 := by omega
  refine ⟨fun hMagic ↦ ?_, fun ⟨hp₂, h, hh, g₁, g₂, hg₁, hg₂, hsum12⟩ ↦ ?_⟩
  · obtain ⟨ℓ, g, hℓ⟩ := isVertexMagic_iff.mp hMagic
    have hne := (isVertexMagicLabeling_iff.mp hℓ).1
    have hp₂ : p₂ = 0 := count_eq_zero_of_nb2 hℓ 4 1 3 rfl (by decide) (by decide)
    have hf0 : ℓ (Sum.inl 0) = g := apply_inl_eq_of_count_ne_zero hℓ (w := 0) hp₁_ne
    have hw4 := inl_eq_2 hℓ 4 1 3 rfl (by decide) (by decide)
    have hw3 := inl_eq_3 hℓ 3 1 2 4 rfl (by decide) (by decide) (by decide)
    have hw1 := inl_eq_4 hℓ 1 0 2 3 4 hp₂ (by decide) (by decide) (by decide) (by decide)
    have h24_eq : ℓ (Sum.inl 2) + ℓ (Sum.inl 4) = ℓ (Sum.inl 3) :=
      add_left_cancel (hw3.trans hw4.symm)
    have h2f3 : 2 • ℓ (Sum.inl 3) = 0 := by
      have hcalc : g + 2 • ℓ (Sum.inl 3) = g := by
        calc g + 2 • ℓ (Sum.inl 3)
            = ℓ (Sum.inl 0) + ((ℓ (Sum.inl 2) + ℓ (Sum.inl 4)) + ℓ (Sum.inl 3)) := by
              rw [hf0, h24_eq, two_nsmul]
          _ = ℓ (Sum.inl 0) + (ℓ (Sum.inl 2) + (ℓ (Sum.inl 3) + ℓ (Sum.inl 4))) := by abel
          _ = g := hw1
      exact add_left_cancel (hcalc.trans (add_zero g).symm)
    exact ⟨hp₂, ℓ (Sum.inl 3), isInvolution_iff.mpr ⟨hne (Sum.inl 3), h2f3⟩,
      ℓ (Sum.inl 2), ℓ (Sum.inl 4), hne (Sum.inl 2), hne (Sum.inl 4), h24_eq⟩
  · subst hp₂
    obtain ⟨hh0, h2h⟩ := isInvolution_iff.mp hh
    have hg₁h : g₁ ≠ h := by
      rintro rfl
      exact hg₂ (add_left_cancel (hsum12.trans (add_zero g₁).symm))
    have hpair : ∃ a b : A, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b := ⟨g₁, h, hg₁, hh0, hg₁h⟩
    have hg₁_add_h : g₁ + h ≠ 0 :=
      fun hz ↦ hg₁h (by rw [eq_neg_of_add_eq_zero_left hz, hh.neg_eq])
    let f : Fin 5 → A := ![g₁, g₁ + h, g₁, h, g₂]
    let s : Fin 5 → A := ![h, 0, 0, 0, 0]
    refine isVertexMagic_attachPendants_of_sums f s g₁
      (fin5_all hg₁ hg₁_add_h hg₁ hh0 hg₂)
      (fin5_all (fun _ ↦ rfl) (fun hc ↦ absurd rfl hc) (fun hc ↦ absurd rfl hc)
        (fun hc ↦ absurd rfl hc) (fun hc ↦ absurd rfl hc))
      (fin5_all (Or.inr (exists_nonzero_sum_of_one_le_of_exists_pair hpair hh0 hp₁))
        (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
      (fin5_all ?_ ?_ ?_ ?_ ?_)
    · rw [nbSum_eq_1 f 1 (by decide)]; simp only [f, s, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [add_assoc, ← two_nsmul, h2h, add_zero]
    · rw [nbSum_eq_4 f 0 2 3 4 (by decide) (by decide) (by decide) (by decide)]
      simp only [f, s, Matrix.cons_val, add_zero]
      calc g₁ + (g₁ + (h + g₂)) = g₁ + ((g₁ + g₂) + h) := by abel
        _ = g₁ + 2 • h := by rw [hsum12, two_nsmul]
        _ = g₁ := by rw [h2h, add_zero]
    · rw [nbSum_eq_2 f 1 3 (by decide) (by decide)]; simp only [f, s, Matrix.cons_val, add_zero]
      rw [add_assoc, ← two_nsmul, h2h, add_zero]
    · rw [nbSum_eq_3 f 1 2 4 (by decide) (by decide) (by decide)]
      simp only [f, s, Matrix.cons_val, add_zero]
      rw [hsum12, add_assoc, ← two_nsmul, h2h, add_zero]
    · rw [nbSum_eq_2 f 1 3 (by decide) (by decide)]; simp only [f, s, Matrix.cons_val, add_zero]
      rw [add_assoc, ← two_nsmul, h2h, add_zero]

/-- For any additive abelian group `A`, `bicyclicM14 p₁ p₂` is `A`-vertex magic if and only if
`p₁ = 0`, `p₂ = 0`, and there exist `g, h₁, h₂ : A` such that `h₁ ≠ 0`, `h₂ ≠ 0`, `h₁ ≠ h₂`,
`g = 2 • h₁`, and `g = 2 • h₂`. -/
theorem prop_4_13_bicyclicM14_isVertexMagic_iff {A : Type*} [AddCommGroup A] (p₁ p₂ : ℕ) :
    (bicyclicM14 p₁ p₂).IsVertexMagic A ↔
      p₁ = 0 ∧ p₂ = 0 ∧
        ∃ g h₁ h₂ : A, h₁ ≠ 0 ∧ h₂ ≠ 0 ∧ h₁ ≠ h₂ ∧ g = 2 • h₁ ∧ g = 2 • h₂ := by
  refine ⟨fun hMagic ↦ ?_, fun ⟨hp₁, hp₂, g, h₁, h₂, hh₁, hh₂, hne12, hg1, hg2⟩ ↦ ?_⟩
  · obtain ⟨ℓ, g, hℓ⟩ := isVertexMagic_iff.mp hMagic
    have hne := (isVertexMagicLabeling_iff.mp hℓ).1
    have hp₁ : p₁ = 0 := count_eq_zero_of_nb2 hℓ 5 0 4 rfl (by decide) (by decide)
    have hp₂ : p₂ = 0 := count_eq_zero_of_nb2 hℓ 2 1 3 rfl (by decide) (by decide)
    have hw5 := inl_eq_2 hℓ 5 0 4 rfl (by decide) (by decide)
    have hw2 := inl_eq_2 hℓ 2 1 3 rfl (by decide) (by decide)
    have hw4 := inl_eq_2 hℓ 4 3 5 rfl (by decide) (by decide)
    have hw0 := inl_eq_2 hℓ 0 1 5 hp₁ (by decide) (by decide)
    have hw1 := inl_eq_3 hℓ 1 0 2 3 hp₂ (by decide) (by decide) (by decide)
    have hw3 := inl_eq_3 hℓ 3 1 2 4 rfl (by decide) (by decide) (by decide)
    have hf13 : ℓ (Sum.inl 1) = ℓ (Sum.inl 3) := add_right_cancel (hw0.trans hw4.symm)
    have hf15 : ℓ (Sum.inl 1) = ℓ (Sum.inl 5) := by
      rw [← hf13] at hw2
      exact add_left_cancel (hw2.trans hw0.symm)
    have hg_f5 : g = 2 • ℓ (Sum.inl 5) := by
      rw [hf15, ← two_nsmul] at hw0
      exact hw0.symm
    have hf04 : ℓ (Sum.inl 0) = ℓ (Sum.inl 4) := by
      rw [← hf13] at hw1
      calc ℓ (Sum.inl 0)
          = (ℓ (Sum.inl 0) + (ℓ (Sum.inl 2) + ℓ (Sum.inl 1))) -
              (ℓ (Sum.inl 1) + ℓ (Sum.inl 2)) := by abel
        _ = (ℓ (Sum.inl 1) + (ℓ (Sum.inl 2) + ℓ (Sum.inl 4))) -
              (ℓ (Sum.inl 1) + ℓ (Sum.inl 2)) := by rw [hw1, hw3]
        _ = ℓ (Sum.inl 4) := by abel
    have hg_f0 : g = 2 • ℓ (Sum.inl 0) := by
      rw [← hf04, ← two_nsmul] at hw5
      exact hw5.symm
    have hf2 : ℓ (Sum.inl 2) = ℓ (Sum.inl 5) - ℓ (Sum.inl 0) := by
      rw [hf13.symm.trans hf15, hg_f5, two_nsmul] at hw1
      calc ℓ (Sum.inl 2)
          = (ℓ (Sum.inl 0) + (ℓ (Sum.inl 2) + ℓ (Sum.inl 5))) -
              (ℓ (Sum.inl 0) + ℓ (Sum.inl 5)) := by abel
        _ = (ℓ (Sum.inl 5) + ℓ (Sum.inl 5)) - (ℓ (Sum.inl 0) + ℓ (Sum.inl 5)) := by rw [hw1]
        _ = ℓ (Sum.inl 5) - ℓ (Sum.inl 0) := by abel
    exact ⟨hp₁, hp₂, g, ℓ (Sum.inl 0), ℓ (Sum.inl 5), hne (Sum.inl 0), hne (Sum.inl 5),
      fun heq ↦ hne (Sum.inl 2) (by rw [hf2, heq, sub_self]), hg_f0, hg_f5⟩
  · subst hp₁; subst hp₂
    let f : Fin 6 → A := ![h₁, h₂, h₂ - h₁, h₂, h₁, h₂]
    refine isVertexMagic_attachPendants_of_zero (fin6_all rfl rfl rfl rfl rfl rfl) f g
      (fin6_all hh₁ hh₂ (sub_ne_zero.mpr hne12.symm) hh₂ hh₁ hh₂)
      (fin6_all ?_ ?_ ?_ ?_ ?_ ?_)
    · rw [nbSum_eq_2 f 1 5 (by decide) (by decide)]; simp [f, hg2, two_nsmul]
    · rw [nbSum_eq_3 f 0 2 3 (by decide) (by decide) (by decide)]; simp [f, hg2, two_nsmul]; abel
    · rw [nbSum_eq_2 f 1 3 (by decide) (by decide)]; simp [f, hg2, two_nsmul]
    · rw [nbSum_eq_3 f 1 2 4 (by decide) (by decide) (by decide)]; simp [f, hg2, two_nsmul]
    · rw [nbSum_eq_2 f 3 5 (by decide) (by decide)]; simp [f, hg2, two_nsmul]
    · rw [nbSum_eq_2 f 0 4 (by decide) (by decide)]; simp [f, hg1, two_nsmul]

/-- For any `p₁, p₂ : ℕ`, `bicyclicM9 p₁ p₂` is not group vertex magic. -/
theorem cor_4_11_bicyclicM9_not_isGroupVertexMagic (p₁ p₂ : ℕ) :
    ¬ (bicyclicM9 p₁ p₂).IsGroupVertexMagic := by
  intro hG
  by_cases hp₂ : 1 ≤ p₂
  · obtain ⟨_, g, h, _, _, hgh, h4⟩ :=
      (prop_4_8_bicyclicM9_isVertexMagic_iff (A := ZMod 3) (by decide) hp₂).mp
        (hG.isVertexMagic (ZMod 3))
    exact (by decide : ∀ x y : ZMod 3, x ≠ y → 4 • (x - y) ≠ 0) g h hgh h4
  · have hz₂ : p₂ = 0 := by omega
    subst hz₂
    obtain ⟨ℓ, g, hℓ⟩ := isVertexMagic_iff.mp (hG.isVertexMagic (ZMod 2))
    have hp₁ : p₁ = 0 := count_eq_zero_of_nb2 hℓ 4 0 5 rfl (by decide) (by decide)
    subst hp₁
    have hpar := isVertexMagic_zmod_two_iff.mp (hG.isVertexMagic (ZMod 2))
      (Sum.inl 1) (Sum.inl 2)
    rw [m9Core.degree_attachPendants_inl _ 1, m9Core.degree_attachPendants_inl _ 2] at hpar
    exact absurd hpar (by decide)

/-- For any `p₁, p₂ : ℕ`, `bicyclicM10 p₁ p₂` is not group vertex magic. -/
theorem cor_4_11_bicyclicM10_not_isGroupVertexMagic (p₁ p₂ : ℕ) :
    ¬ (bicyclicM10 p₁ p₂).IsGroupVertexMagic := by
  intro hG
  obtain ⟨_, _, hEven⟩ :=
    (prop_4_9_bicyclicM10_isVertexMagic_iff (A := ZMod 3) p₁ p₂).mp (hG.isVertexMagic (ZMod 3))
  exact absurd hEven (by decide)

/-- The core bicyclic graph `m10Core` is not group vertex magic. -/
theorem not_isGroupVertexMagic_m10Core : ¬ m10Core.IsGroupVertexMagic :=
  fun h ↦ cor_4_11_bicyclicM10_not_isGroupVertexMagic 0 0
    (((attachPendantsIsoOfZero (fin6_all rfl rfl rfl rfl rfl rfl)).isGroupVertexMagic_iff).mpr h)

/-- For any `p₁, p₂ : ℕ`, `bicyclicM12 p₁ p₂` is not group vertex magic. -/
theorem cor_4_11_bicyclicM12_not_isGroupVertexMagic (p₁ p₂ : ℕ) :
    ¬ (bicyclicM12 p₁ p₂).IsGroupVertexMagic := by
  intro hG
  by_cases hp₁ : 1 ≤ p₁
  · obtain ⟨_, h, hh, _⟩ :=
      (prop_4_10_bicyclicM12_isVertexMagic_iff (A := ZMod 3) hp₁).mp (hG.isVertexMagic (ZMod 3))
    obtain ⟨hh0, h2h⟩ := isInvolution_iff.mp hh
    exact (by decide : ∀ x : ZMod 3, x ≠ 0 → 2 • x ≠ 0) h hh0 h2h
  · have hz₁ : p₁ = 0 := by omega
    subst hz₁
    obtain ⟨ℓ, g, hℓ⟩ := isVertexMagic_iff.mp (hG.isVertexMagic (ZMod 2))
    have hp₂ : p₂ = 0 := count_eq_zero_of_nb2 hℓ 4 1 3 rfl (by decide) (by decide)
    subst hp₂
    have hpar := isVertexMagic_zmod_two_iff.mp (hG.isVertexMagic (ZMod 2))
      (Sum.inl 0) (Sum.inl 2)
    rw [m12Core.degree_attachPendants_inl _ 0, m12Core.degree_attachPendants_inl _ 2] at hpar
    exact absurd hpar (by decide)

/-- For any `p₁, p₂ : ℕ`, `bicyclicM14 p₁ p₂` is not group vertex magic. -/
theorem cor_4_11_bicyclicM14_not_isGroupVertexMagic (p₁ p₂ : ℕ) :
    ¬ (bicyclicM14 p₁ p₂).IsGroupVertexMagic := by
  intro hG
  obtain ⟨_, _, g, h₁, h₂, _, _, hne12, hg1, hg2⟩ :=
    (prop_4_13_bicyclicM14_isVertexMagic_iff (A := ZMod 3) p₁ p₂).mp (hG.isVertexMagic (ZMod 3))
  exact (by decide : ∀ x y : ZMod 3, x ≠ y → 2 • x ≠ 2 • y) h₁ h₂ hne12 (hg1.symm.trans hg2)

/-! ### 4. Bicyclic Families `M_{11}` and `M_{13}` -/

/-- For any nontrivial additive abelian group `A`, `bicyclicM11 p₁ p₂` is `A`-vertex magic if and
only if `p₁ = 0` and `p₂ = 0`. -/
theorem prop_4_12_bicyclicM11_isVertexMagic_iff {A : Type*} [AddCommGroup A] [Nontrivial A]
    (p₁ p₂ : ℕ) :
    (bicyclicM11 p₁ p₂).IsVertexMagic A ↔ p₁ = 0 ∧ p₂ = 0 := by
  refine ⟨fun hMagic ↦ ?_, fun ⟨hp₁, hp₂⟩ ↦ ?_⟩
  · obtain ⟨ℓ, g, hℓ⟩ := isVertexMagic_iff.mp hMagic
    exact ⟨count_eq_zero_of_nb2 hℓ 6 0 5 rfl (by decide) (by decide),
      count_eq_zero_of_nb2 hℓ 2 1 3 rfl (by decide) (by decide)⟩
  · subst hp₁; subst hp₂
    obtain ⟨g, hg0⟩ := exists_ne (0 : A)
    have hng0 : -g ≠ 0 := neg_ne_zero.mpr hg0
    let f : Fin 7 → A := ![-g, -g, g, g, -g, g, g]
    refine isVertexMagic_attachPendants_of_zero (fin7_all rfl rfl rfl rfl rfl rfl rfl) f 0
      (fin7_all hng0 hng0 hg0 hg0 hng0 hg0 hg0)
      (fin7_all ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · rw [nbSum_eq_4 f 1 4 5 6 (by decide) (by decide) (by decide) (by decide)]
      simp [f]
    · rw [nbSum_eq_2 f 0 2 (by decide) (by decide)]; simp [f]
    · rw [nbSum_eq_2 f 1 3 (by decide) (by decide)]; simp [f]
    · rw [nbSum_eq_2 f 2 4 (by decide) (by decide)]; simp [f]
    · rw [nbSum_eq_2 f 0 3 (by decide) (by decide)]; simp [f]
    · rw [nbSum_eq_2 f 0 6 (by decide) (by decide)]; simp [f]
    · rw [nbSum_eq_2 f 0 5 (by decide) (by decide)]; simp [f]

/-- The bicyclic graph `bicyclicM11 0 0` is group vertex magic. -/
theorem prop_4_12_bicyclicM11_zero_isGroupVertexMagic :
    (bicyclicM11 0 0).IsGroupVertexMagic :=
  isGroupVertexMagic_iff.mpr fun A _ _ ↦
    (prop_4_12_bicyclicM11_isVertexMagic_iff (A := A) 0 0).mpr ⟨rfl, rfl⟩

/-- The core bicyclic graph `m11Core` is group vertex magic. -/
theorem isGroupVertexMagic_m11Core : m11Core.IsGroupVertexMagic :=
  ((attachPendantsIsoOfZero (fin7_all rfl rfl rfl rfl rfl rfl rfl)).isGroupVertexMagic_iff).mp
    prop_4_12_bicyclicM11_zero_isGroupVertexMagic

/-- The core graph `m11Core` is bicyclic. -/
theorem isBicyclic_m11Core : m11Core.IsBicyclic := by
  rw [isBicyclic_iff]
  refine ⟨connected_of_forall_reachable_zero (fin7_all (Reachable.refl _)
    (Adj.reachable (by decide))
    ((Adj.reachable (v := 1) (by decide)).trans (Adj.reachable (by decide)))
    ((Adj.reachable (v := 4) (by decide)).trans (Adj.reachable (by decide)))
    (Adj.reachable (by decide)) (Adj.reachable (by decide))
    (Adj.reachable (by decide))), by decide⟩

/-- The core graph `m11Core` has diameter `3`. -/
theorem diam_m11Core : m11Core.diam = 3 := by
  have h0_le2 : ∀ u : Fin 7, m11Core.edist u 0 ≤ 2 :=
    fin7_all ((edist_le_one_iff_adj_or_eq.mpr (Or.inr rfl)).trans (by decide))
      ((edist_le_one_iff_adj_or_eq.mpr (Or.inl (by decide))).trans (by decide))
      ((edist_trans 2 1 0).trans (add_le_add
        (edist_le_one_iff_adj_or_eq.mpr (Or.inl (by decide)))
        (edist_le_one_iff_adj_or_eq.mpr (Or.inl (by decide)))))
      ((edist_trans 3 4 0).trans (add_le_add
        (edist_le_one_iff_adj_or_eq.mpr (Or.inl (by decide)))
        (edist_le_one_iff_adj_or_eq.mpr (Or.inl (by decide)))))
      ((edist_le_one_iff_adj_or_eq.mpr (Or.inl (by decide))).trans (by decide))
      ((edist_le_one_iff_adj_or_eq.mpr (Or.inl (by decide))).trans (by decide))
      ((edist_le_one_iff_adj_or_eq.mpr (Or.inl (by decide))).trans (by decide))
  have hclass : ∀ u : Fin 7, m11Core.edist u 0 ≤ 1 ∨ u = 2 ∨ u = 3 :=
    fin7_all (Or.inl (edist_le_one_iff_adj_or_eq.mpr (Or.inr rfl)))
      (Or.inl (edist_le_one_iff_adj_or_eq.mpr (Or.inl (by decide))))
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
      (Or.inl (edist_le_one_iff_adj_or_eq.mpr (Or.inl (by decide))))
      (Or.inl (edist_le_one_iff_adj_or_eq.mpr (Or.inl (by decide))))
      (Or.inl (edist_le_one_iff_adj_or_eq.mpr (Or.inl (by decide))))
  refine diam_eq_three_of_ediam_bounds (fun u v ↦ ?_) (u₀ := 2) (v₀ := 5)
    (by decide) (by decide) ?_
  · rcases hclass u with hu1 | hu23
    · exact (edist_trans u 0 v).trans
        ((add_le_add hu1 (edist_comm.trans_le (h0_le2 v))).trans (by decide))
    · rcases hclass v with hv1 | hv23
      · exact (edist_trans u 0 v).trans
          ((add_le_add (h0_le2 u) (edist_comm.trans_le hv1)).trans (by decide))
      · rcases hu23 with rfl | rfl <;> rcases hv23 with rfl | rfl
        · exact (edist_le_one_iff_adj_or_eq.mpr (Or.inr rfl)).trans (by decide)
        · exact (edist_le_one_iff_adj_or_eq.mpr (Or.inl (by decide))).trans (by decide)
        · exact (edist_le_one_iff_adj_or_eq.mpr (Or.inl (by decide))).trans (by decide)
        · exact (edist_le_one_iff_adj_or_eq.mpr (Or.inr rfl)).trans (by decide)
  · ext z
    simp only [Set.mem_empty_iff_false, iff_false, mem_commonNeighbors]
    fin_cases z <;> decide

/-- The graph `bicyclicM11 0 0` is bicyclic. -/
theorem isBicyclic_bicyclicM11_zero : (bicyclicM11 0 0).IsBicyclic :=
  (m11Core.isBicyclic_attachPendants_iff _).mpr isBicyclic_m11Core

/-- The graph `bicyclicM11 0 0` has diameter `3`. -/
theorem diam_bicyclicM11_zero : (bicyclicM11 0 0).diam = 3 :=
  (iso_diam_eq (attachPendantsIsoOfZero
    (fin7_all rfl rfl rfl rfl rfl rfl rfl))).trans diam_m11Core

/-- For any additive abelian group `A` and any `p₁, p₂ : ℕ`, `bicyclicM13 p₁ p₂` is not
`A`-vertex magic. -/
theorem prop_4_14_bicyclicM13_not_isVertexMagic {A : Type*} [AddCommGroup A] (p₁ p₂ : ℕ) :
    ¬ (bicyclicM13 p₁ p₂).IsVertexMagic A := by
  intro hMagic
  obtain ⟨ℓ, g, hℓ⟩ := isVertexMagic_iff.mp hMagic
  have hp₁ : p₁ = 0 := count_eq_zero_of_nb2 hℓ 4 0 3 rfl (by decide) (by decide)
  have hp₂ : p₂ = 0 := count_eq_zero_of_nb2 hℓ 2 1 3 rfl (by decide) (by decide)
  subst hp₁; subst hp₂
  have hw4 := inl_eq_2 hℓ 4 0 3 rfl (by decide) (by decide)
  have hw1 := inl_eq_3 hℓ 1 0 2 3 rfl (by decide) (by decide) (by decide)
  refine (isVertexMagicLabeling_iff.mp hℓ).1 (Sum.inl 2) ?_
  calc ℓ (Sum.inl 2)
      = (ℓ (Sum.inl 0) + (ℓ (Sum.inl 2) + ℓ (Sum.inl 3))) -
          (ℓ (Sum.inl 0) + ℓ (Sum.inl 3)) := by abel
    _ = g - g := by rw [hw1, hw4]
    _ = 0 := sub_self g

end Papers.arxiv_2303_04588
