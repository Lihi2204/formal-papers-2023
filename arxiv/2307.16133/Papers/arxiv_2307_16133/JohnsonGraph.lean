module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingwen Wang, Ying Jiang, Shiguang Feng,
   Lvzhou Li, "Universal approach to deterministic spatial search via alternating quantum
   walks", arXiv:2307.16133, https://arxiv.org/abs/2307.16133. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16133.SearchFramework

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Spatial Search on Johnson Graphs (Theorem 2)

Formalizes Theorem 2 (`\label{th2}`, `main.tex:368-375`) from Wang, Jiang, Feng, and Li
(`arXiv:2307.16133`) unconditionally under standard Lean axioms, via a self-contained algebraic
derivation of the Johnson graph Laplacian spectrum using the up/down inclusion operators on
`k`-subsets.

## Main definitions

* `Papers.arxiv_2307_16133.KSubset`: the finite type `{ s : Finset (Fin n) // s.card = k }` of
  `k`-subsets of `Fin n`, with cardinality `n.choose k`.
* `Papers.arxiv_2307_16133.johnsonGraph`: the Johnson graph `J(n, k)` on `KSubset n k` where two
  `k`-subsets are adjacent iff their intersection has cardinality `k - 1`.

## Main results

* `Papers.arxiv_2307_16133.connected_johnsonGraph`: `J(n, k)` is connected for all `k ≤ n`.
* `Papers.arxiv_2307_16133.isVertexTransitive_johnsonGraph`: `J(n, k)` is vertex-transitive.
* `Papers.arxiv_2307_16133.lapMatrix_johnsonGraph_eigenvalues`: for `1 ≤ k` and `2 * k ≤ n`,
  the Laplacian eigenvalues of `J(n, k)` are exactly `μ_ℓ = ℓ * (n + 1 - ℓ)` (`0 ≤ ℓ ≤ k`) with
  exact multiplicities `m_0 = 1` and `m_ℓ = n.choose ℓ - n.choose (ℓ - 1)` for `1 ≤ ℓ ≤ k`.
* `Papers.arxiv_2307_16133.theorem2_johnsonGraph`: **Theorem 2**: for every
  fixed `k ≥ 1`, there exist `C > 0` (`C = 5 ^ k / 2`) and `n₀` (`n₀ = 6 * k`) such that for every
  `n ≥ n₀`, there exist marked-vertex-independent parameters `(p, γ, θ, t)` with
  `p ≤ C * √(n.choose k)` such that `altSearchProd` deterministically finds any marked vertex
  `m : KSubset n k` from `|s⟩` with measurement probability `1`.
-/

public section

open scoped BigOperators ComplexConjugate Matrix InnerProductSpace
open Cslib.Quantum

namespace Papers.arxiv_2307_16133

/-! ### 1. Johnson Graph Definition, Cardinality, Connectedness, and Vertex-Transitivity -/

section JohnsonBasics

/-- The type of `k`-element subsets of `Fin n` (`main.tex:365`). -/
abbrev KSubset (n k : ℕ) : Type :=
  { s : Finset (Fin n) // s.card = k }

/-- Cardinality of `KSubset n k` equals `n.choose k`. -/
theorem card_kSubset (n k : ℕ) : Fintype.card (KSubset n k) = n.choose k := by
  let e : KSubset n k ≃ (Finset.powersetCard k (Finset.univ : Finset (Fin n))) :=
    { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
      invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- The Johnson graph `J(n, k)` (`main.tex:365`): vertices are `k`-subsets of `Fin n`, with two
subsets adjacent iff their intersection has cardinality `k - 1`. -/
def johnsonGraph (n k : ℕ) : SimpleGraph (KSubset n k) where
  Adj s t := (s.val ∩ t.val).card + 1 = k
  symm := ⟨fun _ _ h ↦ by rwa [Finset.inter_comm]⟩
  loopless := ⟨fun s h ↦ by rw [Finset.inter_self, s.property] at h; omega⟩

/-- Decidable adjacency instance for `johnsonGraph n k`. -/
local instance instDecidableRelJohnsonGraph (n k : ℕ) :
    DecidableRel (johnsonGraph n k).Adj :=
  fun s t ↦ inferInstanceAs (Decidable ((s.val ∩ t.val).card + 1 = k))

/-- Adjacency criterion for `johnsonGraph n k`. -/
theorem johnsonGraph_adj_iff (n k : ℕ) (s t : KSubset n k) :
    (johnsonGraph n k).Adj s t ↔ (s.val ∩ t.val).card + 1 = k := by rfl

/-- Swap characterization of Johnson adjacency: `s` and `t` are adjacent iff `t` is obtained from
`s` by removing one element `x ∈ s` and inserting one element `y ∉ s`. -/
theorem johnsonGraph_adj_iff_exists_swap {n k : ℕ} (s t : KSubset n k) :
    (johnsonGraph n k).Adj s t ↔
      ∃ x ∈ s.val, ∃ y ∉ s.val, t.val = insert y (s.val.erase x) := by
  rw [johnsonGraph_adj_iff]
  constructor
  · intro h
    have hsd : (s.val \ t.val).card = 1 := by
      have hs := Finset.card_sdiff_add_card_inter s.val t.val
      rw [s.property] at hs; omega
    have htd : (t.val \ s.val).card = 1 := by
      have ht := Finset.card_sdiff_add_card_inter t.val s.val
      rw [Finset.inter_comm, t.property] at ht; omega
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hsd
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp htd
    have hx_mem : x ∈ s.val \ t.val := by rw [hx_eq]; simp
    have hy_mem : y ∈ t.val \ s.val := by rw [hy_eq]; simp
    refine ⟨x, (Finset.mem_sdiff.mp hx_mem).1, y, (Finset.mem_sdiff.mp hy_mem).2, ?_⟩
    ext z
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hzt
      by_cases hzs : z ∈ s.val
      · right
        refine ⟨?_, hzs⟩
        intro hzx; subst hzx
        exact (Finset.mem_sdiff.mp hx_mem).2 hzt
      · left
        have hz_ts : z ∈ t.val \ s.val := Finset.mem_sdiff.mpr ⟨hzt, hzs⟩
        rw [hy_eq, Finset.mem_singleton] at hz_ts
        exact hz_ts
    · rintro (rfl | ⟨hzx, hzs⟩)
      · exact (Finset.mem_sdiff.mp hy_mem).1
      · by_contra hzt
        have hz_st : z ∈ s.val \ t.val := Finset.mem_sdiff.mpr ⟨hzs, hzt⟩
        rw [hx_eq, Finset.mem_singleton] at hz_st
        exact hzx hz_st
  · rintro ⟨x, hxs, y, hys, ht⟩
    have hinter : s.val ∩ t.val = s.val.erase x := by
      ext z
      rw [ht, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hzs, rfl | ⟨hzx, _⟩⟩
        · exact absurd hzs hys
        · exact ⟨hzx, hzs⟩
      · rintro ⟨hzx, hzs⟩
        exact ⟨hzs, Or.inr ⟨hzx, hzs⟩⟩
    rw [hinter, Finset.card_erase_of_mem hxs, s.property]
    have hk : 1 ≤ k := by
      have := Finset.card_pos.mpr ⟨x, hxs⟩
      omega
    omega

/-- `J(n, k)` is connected whenever `k ≤ n`. -/
theorem connected_johnsonGraph {n k : ℕ} (hkn : k ≤ n) : (johnsonGraph n k).Connected := by
  have hne : Nonempty (KSubset n k) := by
    have hcard : 0 < Fintype.card (KSubset n k) := by
      rw [card_kSubset]; exact Nat.choose_pos hkn
    exact Fintype.card_pos_iff.mp hcard
  refine SimpleGraph.Connected.mk fun s t ↦ ?_
  suffices ∀ d : ℕ, ∀ s : KSubset n k, (s.val \ t.val).card = d →
      (johnsonGraph n k).Reachable s t by
    exact this _ s rfl
  intro d
  induction d with
  | zero =>
    intro s hs0
    have hsub : s.val ⊆ t.val := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hs0)
    have heq : s = t := Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [s.2, t.2]))
    subst heq; exact SimpleGraph.Reachable.refl s
  | succ d ih =>
    intro s hsd
    have hne_st : (s.val \ t.val).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hne_st
    have hxs : x ∈ s.val := (Finset.mem_sdiff.mp hx).1
    have hxt : x ∉ t.val := (Finset.mem_sdiff.mp hx).2
    have hts_card : (t.val \ s.val).card = d + 1 := by
      have h1 := Finset.card_sdiff_add_card_inter s.val t.val
      have h2 := Finset.card_sdiff_add_card_inter t.val s.val
      rw [Finset.inter_comm] at h2
      rw [s.2] at h1; rw [t.2] at h2; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (t.val \ s.val).card)
    have hyt : y ∈ t.val := (Finset.mem_sdiff.mp hy).1
    have hys : y ∉ s.val := (Finset.mem_sdiff.mp hy).2
    have hy_er : y ∉ s.val.erase x := fun h ↦ hys (Finset.mem_of_mem_erase h)
    let u : KSubset n k :=
      ⟨insert y (s.val.erase x), by
        rw [Finset.card_insert_of_notMem hy_er, Finset.card_erase_of_mem hxs, s.2]
        have := Finset.card_pos.mpr ⟨x, hxs⟩; omega⟩
    have hadj : (johnsonGraph n k).Adj s u :=
      (johnsonGraph_adj_iff_exists_swap s u).mpr ⟨x, hxs, y, hys, rfl⟩
    have hu_sdiff : u.val \ t.val = (s.val \ t.val).erase x := by
      ext z
      simp only [u, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hzx, hzs⟩, hzt⟩
        · exact absurd hyt hzt
        · exact ⟨hzx, hzs, hzt⟩
      · rintro ⟨hzx, hzs, hzt⟩
        exact ⟨Or.inr ⟨hzx, hzs⟩, hzt⟩
    have hu_card : (u.val \ t.val).card = d := by
      rw [hu_sdiff, Finset.card_erase_of_mem hx, hsd]; omega
    exact hadj.reachable.trans (ih u hu_card)

/-- `J(n, k)` is vertex-transitive for all `n, k`. -/
theorem isVertexTransitive_johnsonGraph (n k : ℕ) : IsVertexTransitive (johnsonGraph n k) := by
  rw [isVertexTransitive_iff]
  intro s t
  have hc1 : Fintype.card { a : Fin n // a ∈ s.val } = Fintype.card { a : Fin n // a ∈ t.val } := by
    rw [Fintype.card_coe, Fintype.card_coe, s.property, t.property]
  have hc2 : Fintype.card { a : Fin n // a ∉ s.val } = Fintype.card { a : Fin n // a ∉ t.val } := by
    have hs : Fintype.card { a : Fin n // a ∉ s.val } = (s.valᶜ).card := by
      have e : { a : Fin n // a ∉ s.val } ≃ { a : Fin n // a ∈ s.valᶜ } :=
        { toFun := fun a ↦ ⟨a.1, Finset.mem_compl.mpr a.2⟩
          invFun := fun a ↦ ⟨a.1, Finset.mem_compl.mp a.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr e, Fintype.card_coe]
    have ht : Fintype.card { a : Fin n // a ∉ t.val } = (t.valᶜ).card := by
      have e : { a : Fin n // a ∉ t.val } ≃ { a : Fin n // a ∈ t.valᶜ } :=
        { toFun := fun a ↦ ⟨a.1, Finset.mem_compl.mpr a.2⟩
          invFun := fun a ↦ ⟨a.1, Finset.mem_compl.mp a.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr e, Fintype.card_coe]
    rw [hs, ht, Finset.card_compl, Finset.card_compl, s.property, t.property]
  let e1 : { a : Fin n // a ∈ s.val } ≃ { a : Fin n // a ∈ t.val } := Fintype.equivOfCardEq hc1
  let e2 : { a : Fin n // a ∉ s.val } ≃ { a : Fin n // a ∉ t.val } := Fintype.equivOfCardEq hc2
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ s.val)).symm.trans ((Equiv.sumCongr e1 e2).trans
      (Equiv.sumCompl (· ∈ t.val)))
  have hσ_mem : ∀ a : Fin n, σ a ∈ t.val ↔ a ∈ s.val := by
    intro a
    by_cases ha : a ∈ s.val
    · have hval : σ a = (e1 ⟨a, ha⟩).val := by
        simp [σ, Equiv.sumCompl_symm_apply_of_pos ha]
      rw [hval]
      exact ⟨fun _ ↦ ha, fun _ ↦ (e1 ⟨a, ha⟩).property⟩
    · have hval : σ a = (e2 ⟨a, ha⟩).val := by
        simp [σ, Equiv.sumCompl_symm_apply_of_neg ha]
      rw [hval]
      exact ⟨fun h ↦ absurd h (e2 ⟨a, ha⟩).property, fun h ↦ absurd h ha⟩
  let act : KSubset n k ≃ KSubset n k :=
    { toFun := fun u ↦ ⟨u.val.map σ.toEmbedding, by rw [Finset.card_map, u.property]⟩
      invFun := fun u ↦ ⟨u.val.map σ.symm.toEmbedding, by rw [Finset.card_map, u.property]⟩
      left_inv := fun u ↦ Subtype.ext (by ext a; simp)
      right_inv := fun u ↦ Subtype.ext (by ext a; simp) }
  refine ⟨{ toEquiv := act, map_rel_iff' := ?_ }, ?_⟩
  · intro u v
    simp only [johnsonGraph_adj_iff, act, Equiv.coe_fn_mk]
    have hinter : u.val.map σ.toEmbedding ∩ v.val.map σ.toEmbedding =
        (u.val ∩ v.val).map σ.toEmbedding := by
      ext a
      simp only [Finset.mem_inter, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨⟨b, hbu, rfl⟩, ⟨c, hcv, hbc⟩⟩
        exact ⟨b, ⟨hbu, σ.injective hbc ▸ hcv⟩, rfl⟩
      · rintro ⟨b, ⟨hbu, hbv⟩, rfl⟩
        exact ⟨⟨b, hbu, rfl⟩, ⟨b, hbv, rfl⟩⟩
    rw [hinter, Finset.card_map]
  · apply Subtype.ext
    ext a
    simp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk, act, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨b, hbs, rfl⟩; exact (hσ_mem b).mpr hbs
    · intro hat
      refine ⟨σ.symm a, ?_, σ.apply_symm_apply a⟩
      exact (hσ_mem (σ.symm a)).mp (by simpa using hat)

end JohnsonBasics

/-! ### 2. Up/Down Inclusion Operators and Exact Laplacian Spectrum of `J(n, k)` -/

section JohnsonSpectrum

/-- Local re-export of decidable adjacency for `johnsonGraph n k`. -/
local instance instDecidableRelJohnsonGraph' (n k : ℕ) :
    DecidableRel (johnsonGraph n k).Adj :=
  instDecidableRelJohnsonGraph n k

/-- The up-inclusion linear map `U_j : ℝ^{KSubset n j} →ₗ ℝ^{KSubset n (j + 1)}`,
`(U_j g)(S) = ∑_{x ∈ S} g(S \ {x})`. -/
private noncomputable def upOp (n j : ℕ) :
    EuclideanSpace ℝ (KSubset n j) →ₗ[ℝ] EuclideanSpace ℝ (KSubset n (j + 1)) where
  toFun g := WithLp.toLp 2 fun S ↦
    ∑ x ∈ S.val.attach,
      g.ofLp ⟨S.val.erase x.1, by rw [Finset.card_erase_of_mem x.2, S.property]; omega⟩
  map_add' g₁ g₂ := by ext S; simp [Finset.sum_add_distrib]
  map_smul' c g := by ext S; simp [Finset.mul_sum]

/-- The down-inclusion linear map `D_j : ℝ^{KSubset n (j + 1)} →ₗ ℝ^{KSubset n j}`,
`(D_j f)(A) = ∑_{y ∉ A} f(A ∪ {y})`. -/
private noncomputable def downOp (n j : ℕ) :
    EuclideanSpace ℝ (KSubset n (j + 1)) →ₗ[ℝ] EuclideanSpace ℝ (KSubset n j) where
  toFun f := WithLp.toLp 2 fun A ↦
    ∑ y ∈ A.valᶜ.attach,
      f.ofLp ⟨insert y.1 A.val, by
        rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp y.2), A.property]⟩
  map_add' f₁ f₂ := by ext A; simp [Finset.sum_add_distrib]
  map_smul' c f := by ext A; simp [Finset.mul_sum]

/-- Adjointness `⟪U_j g, f⟫ = ⟪g, D_j f⟫`. -/
private lemma inner_upOp_eq_inner_downOp (n j : ℕ)
    (g : EuclideanSpace ℝ (KSubset n j)) (f : EuclideanSpace ℝ (KSubset n (j + 1))) :
    inner ℝ (upOp n j g) f = inner ℝ g (downOp n j f) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [upOp, downOp, LinearMap.coe_mk, AddHom.coe_mk,
    RCLike.inner_apply, conj_trivial, Finset.mul_sum, Finset.sum_mul]
  let P := { p : KSubset n (j + 1) × Fin n // p.2 ∈ p.1.val }
  let Q := { q : KSubset n j × Fin n // q.2 ∈ q.1.valᶜ }
  let e : P ≃ Q :=
    { toFun := fun p ↦
        ⟨(⟨p.1.1.val.erase p.1.2, by rw [Finset.card_erase_of_mem p.2, p.1.1.property]; omega⟩,
          p.1.2), Finset.mem_compl.mpr (Finset.notMem_erase _ _)⟩
      invFun := fun q ↦
        ⟨(⟨insert q.1.2 q.1.1.val, by
            rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp q.2), q.1.1.property]⟩,
          q.1.2), Finset.mem_insert_self _ _⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext (Subtype.ext (Finset.insert_erase p.2)) rfl)
      right_inv := fun q ↦ Subtype.ext (Prod.ext
        (Subtype.ext (Finset.erase_insert (Finset.mem_compl.mp q.2))) rfl) }
  have hL : ∑ S : KSubset n (j + 1), ∑ x ∈ S.val.attach,
      f.ofLp S * g.ofLp ⟨S.val.erase x.1, by
        rw [Finset.card_erase_of_mem x.2, S.property]; omega⟩ =
      ∑ p : P, f.ofLp p.1.1 * g.ofLp ⟨p.1.1.val.erase p.1.2, by
        rw [Finset.card_erase_of_mem p.2, p.1.1.property]; omega⟩ := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij (fun s ↦ ⟨(s.1, s.2.1), s.2.2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ ?_) (fun p _ ↦ ?_) (fun _ _ ↦ rfl)
    · have h1 : a.1 = b.1 := congrArg (fun p : P ↦ p.1.1) h
      have h2 : a.2.1 = b.2.1 := congrArg (fun p : P ↦ p.1.2) h
      cases a; cases b; dsimp only at h1 h2; subst h1
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext h2))
    · exact ⟨⟨p.1.1, ⟨p.1.2, p.2⟩⟩, by simp, rfl⟩
  have hR : ∑ A : KSubset n j, ∑ y ∈ A.valᶜ.attach,
      f.ofLp ⟨insert y.1 A.val, by
        rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp y.2), A.property]⟩ * g.ofLp A =
      ∑ q : Q, f.ofLp ⟨insert q.1.2 q.1.1.val, by
        rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp q.2), q.1.1.property]⟩ *
        g.ofLp q.1.1 := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij (fun s ↦ ⟨(s.1, s.2.1), s.2.2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ ?_) (fun q _ ↦ ?_) (fun _ _ ↦ rfl)
    · have h1 : a.1 = b.1 := congrArg (fun q : Q ↦ q.1.1) h
      have h2 : a.2.1 = b.2.1 := congrArg (fun q : Q ↦ q.1.2) h
      cases a; cases b; dsimp only at h1 h2; subst h1
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext h2))
    · exact ⟨⟨q.1.1, ⟨q.1.2, q.2⟩⟩, by simp, rfl⟩
  rw [hL, hR]
  refine Fintype.sum_equiv e _ _ fun p ↦ ?_
  dsimp only [e, Equiv.coe_fn_mk]
  congr 1
  exact congrArg f.ofLp (Subtype.ext (Finset.insert_erase p.2).symm)

/-- Exact degree of every vertex in `J(n, k)` is `k * (n - k)` (for `k ≤ n`). -/
private lemma degree_johnsonGraph {n k : ℕ} (s : KSubset n k) :
    (johnsonGraph n k).degree s = k * (n - k) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hcard_prod : (s.val ×ˢ s.valᶜ).card = k * (n - k) := by
    rw [Finset.card_product, Finset.card_compl, Fintype.card_fin, s.property]
  rw [← hcard_prod]
  symm
  refine Finset.card_bij (fun p hp ↦ (⟨insert p.2 (s.val.erase p.1), by
      have hp1 : p.1 ∈ s.val := (Finset.mem_product.mp hp).1
      have hp2 : p.2 ∉ s.val := Finset.mem_compl.mp (Finset.mem_product.mp hp).2
      have hne : p.2 ∉ s.val.erase p.1 := fun h ↦ hp2 (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hne, Finset.card_erase_of_mem hp1, s.property]
      have := Finset.card_pos.mpr ⟨p.1, hp1⟩; omega⟩ : KSubset n k))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun t ht ↦ ?_)
  · rw [SimpleGraph.mem_neighborFinset, johnsonGraph_adj_iff_exists_swap]
    exact ⟨p.1, (Finset.mem_product.mp hp).1, p.2,
      Finset.mem_compl.mp (Finset.mem_product.mp hp).2, rfl⟩
  · have h1 := Finset.mem_product.mp hp₁
    have h2 := Finset.mem_product.mp hp₂
    have hset : insert p₁.2 (s.val.erase p₁.1) = insert p₂.2 (s.val.erase p₂.1) :=
      congrArg Subtype.val heq
    have hp2_eq : p₁.2 = p₂.2 := by
      have hm : p₁.2 ∈ insert p₂.2 (s.val.erase p₂.1) := by
        rw [← hset]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hm with h | h
      · exact h
      · exact absurd (Finset.mem_of_mem_erase h) (Finset.mem_compl.mp h1.2)
    have hp1_eq : p₁.1 = p₂.1 := by
      by_contra hne
      have hm : p₂.1 ∈ insert p₁.2 (s.val.erase p₁.1) :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, h2.1⟩)
      rw [hset] at hm
      rcases Finset.mem_insert.mp hm with h | h
      · exact (Finset.mem_compl.mp h2.2) (h ▸ h2.1)
      · exact (Finset.mem_erase.mp h).1 rfl
    exact Prod.ext hp1_eq hp2_eq
  · rw [SimpleGraph.mem_neighborFinset, johnsonGraph_adj_iff_exists_swap] at ht
    obtain ⟨x, hxs, y, hys, hteq⟩ := ht
    exact ⟨(x, y), Finset.mem_product.mpr ⟨hxs, Finset.mem_compl.mpr hys⟩, Subtype.ext hteq.symm⟩

/-- Exact formula for `U_j (D_j f)`: `(U_j (D_j f))(S) = (j + 1) f(S) + (A_{J(n, j+1)} f)(S)`. -/
private lemma upOp_downOp_eq_add_adj (n j : ℕ) (f : EuclideanSpace ℝ (KSubset n (j + 1)))
    (S : KSubset n (j + 1)) :
    (upOp n j (downOp n j f)).ofLp S =
      ((j + 1 : ℕ) : ℝ) * f.ofLp S +
        ((johnsonGraph n (j + 1)).adjMatrix ℝ *ᵥ f.ofLp) S := by
  simp only [upOp, downOp, LinearMap.coe_mk, AddHom.coe_mk]
  have hinner_split : ∀ x : { a // a ∈ S.val },
      ∑ y ∈ (S.val.erase x.1)ᶜ.attach,
        f.ofLp ⟨insert y.1 (S.val.erase x.1), by
          rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp y.2),
            Finset.card_erase_of_mem x.2, S.property]; omega⟩ =
      f.ofLp S + ∑ y ∈ S.valᶜ.attach,
        f.ofLp ⟨insert y.1 (S.val.erase x.1), by
          have hy : y.1 ∉ S.val.erase x.1 := fun h ↦
            (Finset.mem_compl.mp y.2) (Finset.mem_of_mem_erase h)
          rw [Finset.card_insert_of_notMem hy, Finset.card_erase_of_mem x.2, S.property]
          omega⟩ := by
    intro x
    have hx_compl : x.1 ∈ (S.val.erase x.1)ᶜ := Finset.mem_compl.mpr (Finset.notMem_erase _ _)
    have hsplit : (S.val.erase x.1)ᶜ = insert x.1 S.valᶜ := by
      ext z; simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert, not_and_or,
        not_not]
    have hx_not_Sc : x.1 ∉ S.valᶜ := by simp [x.2]
    let g : Fin n → ℝ := fun y ↦
      if hy : y ∈ (S.val.erase x.1)ᶜ then
        f.ofLp ⟨insert y (S.val.erase x.1), by
          rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hy),
            Finset.card_erase_of_mem x.2, S.property]; omega⟩
      else 0
    have hL : ∑ y ∈ (S.val.erase x.1)ᶜ.attach,
        f.ofLp ⟨insert y.1 (S.val.erase x.1), by
          rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp y.2),
            Finset.card_erase_of_mem x.2, S.property]; omega⟩ =
        ∑ y ∈ (S.val.erase x.1)ᶜ, g y := by
      rw [← Finset.sum_attach (S.val.erase x.1)ᶜ g]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [g, y.2, ↓reduceDIte]
    have hR : ∑ y ∈ S.valᶜ.attach,
        f.ofLp ⟨insert y.1 (S.val.erase x.1), by
          have hy : y.1 ∉ S.val.erase x.1 := fun h ↦
            (Finset.mem_compl.mp y.2) (Finset.mem_of_mem_erase h)
          rw [Finset.card_insert_of_notMem hy, Finset.card_erase_of_mem x.2, S.property]; omega⟩ =
        ∑ y ∈ S.valᶜ, g y := by
      rw [← Finset.sum_attach S.valᶜ g]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hy' : y.1 ∈ (S.val.erase x.1)ᶜ := by rw [hsplit]; exact Finset.mem_insert_of_mem y.2
      simp only [g, hy', ↓reduceDIte]
    rw [hL, hR, hsplit, Finset.sum_insert hx_not_Sc]
    congr 1
    simp only [g, hx_compl, ↓reduceDIte]
    exact congrArg f.ofLp (Subtype.ext (Finset.insert_erase x.2))
  rw [Finset.sum_congr rfl fun x _ ↦ hinner_split x, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_attach, nsmul_eq_mul]
  have hSc : S.val.card = j + 1 := S.property
  conv_lhs => arg 1; rw [hSc]
  congr 1
  -- Rewrite double sum over `S × Sᶜ` as adjacency-matrix product `∑_{T ~ S} f(T)`.
  rw [Matrix.mulVec, dotProduct]
  have hadj_sum : ∑ T : KSubset n (j + 1),
      (johnsonGraph n (j + 1)).adjMatrix ℝ S T * f.ofLp T =
      ∑ T ∈ (johnsonGraph n (j + 1)).neighborFinset S, f.ofLp T := by
    have hterm : ∀ T : KSubset n (j + 1),
        (johnsonGraph n (j + 1)).adjMatrix ℝ S T * f.ofLp T =
          if T ∈ (johnsonGraph n (j + 1)).neighborFinset S then f.ofLp T else 0 := fun T ↦ by
      simp [SimpleGraph.adjMatrix_apply, SimpleGraph.mem_neighborFinset]
    simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hadj_sum, ← Finset.sum_product']
  refine Finset.sum_nbij (fun p ↦ (⟨insert p.2.1 (S.val.erase p.1.1), by
      have hy : p.2.1 ∉ S.val.erase p.1.1 := fun h ↦
        (Finset.mem_compl.mp p.2.2) (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hy, Finset.card_erase_of_mem p.1.2, S.property]; omega⟩ :
      KSubset n (j + 1)))
    (fun p _ ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun T hT ↦ ?_) (fun _ _ ↦ rfl)
  · rw [SimpleGraph.mem_neighborFinset, johnsonGraph_adj_iff_exists_swap]
    exact ⟨p.1.1, p.1.2, p.2.1, Finset.mem_compl.mp p.2.2, rfl⟩
  · have hset : insert p₁.2.1 (S.val.erase p₁.1.1) = insert p₂.2.1 (S.val.erase p₂.1.1) :=
      congrArg Subtype.val heq
    have hp2_eq : p₁.2.1 = p₂.2.1 := by
      have hm : p₁.2.1 ∈ insert p₂.2.1 (S.val.erase p₂.1.1) := by
        rw [← hset]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hm with h | h
      · exact h
      · exact absurd (Finset.mem_of_mem_erase h) (Finset.mem_compl.mp p₁.2.2)
    have hp1_eq : p₁.1.1 = p₂.1.1 := by
      by_contra hne
      have hm : p₂.1.1 ∈ insert p₁.2.1 (S.val.erase p₁.1.1) :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, p₂.1.2⟩)
      rw [hset] at hm
      rcases Finset.mem_insert.mp hm with h | h
      · exact (Finset.mem_compl.mp p₂.2.2) (h ▸ p₂.1.2)
      · exact (Finset.mem_erase.mp h).1 rfl
    exact Prod.ext (Subtype.ext hp1_eq) (Subtype.ext hp2_eq)
  · rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, johnsonGraph_adj_iff_exists_swap] at hT
    obtain ⟨x, hxs, y, hys, hTeq⟩ := hT
    exact ⟨(⟨x, hxs⟩, ⟨y, Finset.mem_compl.mpr hys⟩),
      Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩),
      Subtype.ext hTeq.symm⟩

/-- Laplacian relation `L_{J(n, j+1)} f = (j+1)(n - j) f - U_j (D_j f)` for `j + 1 ≤ n`. -/
private lemma lapMatrix_johnsonGraph_mulVec {n j : ℕ} (hjn : j + 1 ≤ n)
    (f : EuclideanSpace ℝ (KSubset n (j + 1))) :
    (johnsonGraph n (j + 1)).lapMatrix ℝ *ᵥ f.ofLp =
      ((((j + 1) * (n - j) : ℕ) : ℝ) • f - upOp n j (downOp n j f)).ofLp := by
  funext S
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_mulVec, Pi.sub_apply,
    Matrix.mulVec_diagonal, degree_johnsonGraph, WithLp.ofLp_sub, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, upOp_downOp_eq_add_adj]
  have hnat : ((j + 1) * (n - j) : ℕ) = (j + 1) * (n - (j + 1)) + (j + 1) := by
    have : n - j = (n - (j + 1)) + 1 := by omega
    rw [this]; ring
  rw [hnat]
  push_cast
  ring

/-- Base commutator at `j = 0`: `D_0 (U_0 g) = n • g`. -/
private lemma downOp_upOp_zero (n : ℕ) (g : EuclideanSpace ℝ (KSubset n 0)) :
    downOp n 0 (upOp n 0 g) = (n : ℝ) • g := by
  ext A
  have hA : A.val = ∅ := Finset.card_eq_zero.mp A.property
  simp only [downOp, upOp, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul]
  have hterm : ∀ y : { a // a ∈ A.valᶜ },
      ∑ x ∈ (insert y.1 A.val).attach,
        g.ofLp ⟨(insert y.1 A.val).erase x.1, by
          rw [Finset.card_erase_of_mem x.2,
            Finset.card_insert_of_notMem (Finset.mem_compl.mp y.2), A.property]⟩ = g.ofLp A := by
    intro y
    have hcard : (insert y.1 A.val).attach = {⟨y.1, Finset.mem_insert_self _ _⟩} := by
      ext z
      simp only [Finset.mem_attach, Finset.mem_singleton, true_iff]
      apply Subtype.ext
      rcases Finset.mem_insert.mp z.2 with hz | hz
      · exact hz
      · exact absurd (Eq.mp (congrArg (fun s ↦ z.1 ∈ s) hA) hz) (Finset.notMem_empty _)
    rw [hcard, Finset.sum_singleton]
    exact congrArg g.ofLp (Subtype.ext (Finset.erase_insert (Finset.mem_compl.mp y.2)))
  rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_const, Finset.card_attach,
    Finset.card_compl, Fintype.card_fin, A.property, Nat.sub_zero, nsmul_eq_mul]

/-- Commutator identity `D_{j+1} (U_{j+1} g) - U_j (D_j g) = (n - 2(j+1)) • g`. -/
private lemma downOp_upOp_succ {n j : ℕ} (hjn : j + 1 ≤ n)
    (g : EuclideanSpace ℝ (KSubset n (j + 1))) :
    downOp n (j + 1) (upOp n (j + 1) g) - upOp n j (downOp n j g) =
      ((n : ℝ) - 2 * ((j + 1 : ℕ) : ℝ)) • g := by
  ext A
  simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    downOp, upOp, LinearMap.coe_mk, AddHom.coe_mk]
  -- Expand LHS first term: split `x ∈ insert y A` into `x = y` and `x ∈ A`.
  have hDU : ∑ y ∈ A.valᶜ.attach, ∑ x ∈ (insert y.1 A.val).attach,
      g.ofLp ⟨(insert y.1 A.val).erase x.1, by
        rw [Finset.card_erase_of_mem x.2,
          Finset.card_insert_of_notMem (Finset.mem_compl.mp y.2), A.property]; omega⟩ =
      ((n - (j + 1) : ℕ) : ℝ) * g.ofLp A +
      ∑ y ∈ A.valᶜ.attach, ∑ x ∈ A.val.attach,
        g.ofLp ⟨insert y.1 (A.val.erase x.1), by
          have hy : y.1 ∉ A.val.erase x.1 := fun h ↦
            (Finset.mem_compl.mp y.2) (Finset.mem_of_mem_erase h)
          rw [Finset.card_insert_of_notMem hy, Finset.card_erase_of_mem x.2, A.property]
          omega⟩ := by
    have hinner : ∀ y : { a // a ∈ A.valᶜ },
        ∑ x ∈ (insert y.1 A.val).attach,
          g.ofLp ⟨(insert y.1 A.val).erase x.1, by
            rw [Finset.card_erase_of_mem x.2,
              Finset.card_insert_of_notMem (Finset.mem_compl.mp y.2), A.property]; omega⟩ =
        g.ofLp A + ∑ x ∈ A.val.attach,
          g.ofLp ⟨insert y.1 (A.val.erase x.1), by
            have hy : y.1 ∉ A.val.erase x.1 := fun h ↦
              (Finset.mem_compl.mp y.2) (Finset.mem_of_mem_erase h)
            rw [Finset.card_insert_of_notMem hy, Finset.card_erase_of_mem x.2,
              A.property]; omega⟩ := by
      intro y
      have hyA : y.1 ∉ A.val := Finset.mem_compl.mp y.2
      let h : Fin n → ℝ := fun x ↦
        if hx : x ∈ insert y.1 A.val then
          g.ofLp ⟨(insert y.1 A.val).erase x, by
            rw [Finset.card_erase_of_mem hx, Finset.card_insert_of_notMem hyA, A.property]; omega⟩
        else 0
      have h1 : ∑ x ∈ (insert y.1 A.val).attach,
          g.ofLp ⟨(insert y.1 A.val).erase x.1, by
            rw [Finset.card_erase_of_mem x.2, Finset.card_insert_of_notMem hyA, A.property]
            omega⟩ =
          ∑ x ∈ insert y.1 A.val, h x := by
        rw [← Finset.sum_attach (insert y.1 A.val) h]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [h, x.2, ↓reduceDIte]
      have h2 : ∑ x ∈ A.val.attach,
          g.ofLp ⟨insert y.1 (A.val.erase x.1), by
            have hy' : y.1 ∉ A.val.erase x.1 := fun h ↦ hyA (Finset.mem_of_mem_erase h)
            rw [Finset.card_insert_of_notMem hy', Finset.card_erase_of_mem x.2,
              A.property]; omega⟩ =
          ∑ x ∈ A.val, h x := by
        rw [← Finset.sum_attach A.val h]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hx' : x.1 ∈ insert y.1 A.val := Finset.mem_insert_of_mem x.2
        simp only [h, hx', ↓reduceDIte]
        have hne : y.1 ≠ x.1 := fun heq ↦ hyA (heq ▸ x.2)
        exact congrArg g.ofLp (Subtype.ext (Finset.erase_insert_of_ne hne).symm)
      rw [h1, h2, Finset.sum_insert hyA]
      congr 1
      simp only [h, Finset.mem_insert_self, ↓reduceDIte]
      exact congrArg g.ofLp (Subtype.ext (Finset.erase_insert hyA))
    rw [Finset.sum_congr rfl fun y _ ↦ hinner y, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_attach, Finset.card_compl, Fintype.card_fin, nsmul_eq_mul]
    have hAc : A.val.card = j + 1 := A.property
    conv_lhs => arg 1; rw [hAc]
  -- Expand LHS second term: split `y ∈ (A \ {x})ᶜ` into `y = x` and `y ∈ Aᶜ`.
  have hUD : ∑ x ∈ A.val.attach, ∑ y ∈ (A.val.erase x.1)ᶜ.attach,
      g.ofLp ⟨insert y.1 (A.val.erase x.1), by
        rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp y.2),
          Finset.card_erase_of_mem x.2, A.property]; omega⟩ =
      ((j + 1 : ℕ) : ℝ) * g.ofLp A +
      ∑ x ∈ A.val.attach, ∑ y ∈ A.valᶜ.attach,
        g.ofLp ⟨insert y.1 (A.val.erase x.1), by
          have hy : y.1 ∉ A.val.erase x.1 := fun h ↦
            (Finset.mem_compl.mp y.2) (Finset.mem_of_mem_erase h)
          rw [Finset.card_insert_of_notMem hy, Finset.card_erase_of_mem x.2, A.property]
          omega⟩ := by
    have hinner : ∀ x : { a // a ∈ A.val },
        ∑ y ∈ (A.val.erase x.1)ᶜ.attach,
          g.ofLp ⟨insert y.1 (A.val.erase x.1), by
            rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp y.2),
              Finset.card_erase_of_mem x.2, A.property]; omega⟩ =
        g.ofLp A + ∑ y ∈ A.valᶜ.attach,
          g.ofLp ⟨insert y.1 (A.val.erase x.1), by
            have hy : y.1 ∉ A.val.erase x.1 := fun h ↦
              (Finset.mem_compl.mp y.2) (Finset.mem_of_mem_erase h)
            rw [Finset.card_insert_of_notMem hy, Finset.card_erase_of_mem x.2,
              A.property]; omega⟩ := by
      intro x
      have hx_compl : x.1 ∈ (A.val.erase x.1)ᶜ := Finset.mem_compl.mpr (Finset.notMem_erase _ _)
      have hsplit : (A.val.erase x.1)ᶜ = insert x.1 A.valᶜ := by
        ext z; simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert, not_and_or,
          not_not]
      have hx_not_Ac : x.1 ∉ A.valᶜ := by simp [x.2]
      let h : Fin n → ℝ := fun y ↦
        if hy : y ∈ (A.val.erase x.1)ᶜ then
          g.ofLp ⟨insert y (A.val.erase x.1), by
            rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hy),
              Finset.card_erase_of_mem x.2, A.property]; omega⟩
        else 0
      have h1 : ∑ y ∈ (A.val.erase x.1)ᶜ.attach,
          g.ofLp ⟨insert y.1 (A.val.erase x.1), by
            rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp y.2),
              Finset.card_erase_of_mem x.2, A.property]; omega⟩ =
          ∑ y ∈ (A.val.erase x.1)ᶜ, h y := by
        rw [← Finset.sum_attach (A.val.erase x.1)ᶜ h]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [h, y.2, ↓reduceDIte]
      have h2 : ∑ y ∈ A.valᶜ.attach,
          g.ofLp ⟨insert y.1 (A.val.erase x.1), by
            have hy : y.1 ∉ A.val.erase x.1 := fun h ↦
              (Finset.mem_compl.mp y.2) (Finset.mem_of_mem_erase h)
            rw [Finset.card_insert_of_notMem hy, Finset.card_erase_of_mem x.2,
              A.property]; omega⟩ =
          ∑ y ∈ A.valᶜ, h y := by
        rw [← Finset.sum_attach A.valᶜ h]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hy' : y.1 ∈ (A.val.erase x.1)ᶜ := by rw [hsplit]; exact Finset.mem_insert_of_mem y.2
        simp only [h, hy', ↓reduceDIte]
      rw [h1, h2, hsplit, Finset.sum_insert hx_not_Ac]
      congr 1
      simp only [h, hx_compl, ↓reduceDIte]
      exact congrArg g.ofLp (Subtype.ext (Finset.insert_erase x.2))
    rw [Finset.sum_congr rfl fun x _ ↦ hinner x, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_attach, nsmul_eq_mul]
    have hAc : A.val.card = j + 1 := A.property
    conv_lhs => arg 1; rw [hAc]
  rw [hDU, hUD, Finset.sum_comm (s := A.valᶜ.attach) (t := A.val.attach), Nat.cast_sub hjn]
  ring

/-- Injectivity of `upOp n m` whenever `2 * m < n`. -/
private lemma injective_upOp {n m : ℕ} (hmn : 2 * m < n) : Function.Injective (upOp n m) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  have hnorm_sq : ‖upOp n m g‖ ^ 2 = 0 := by rw [hg, norm_zero, zero_pow (by norm_num)]
  rw [← real_inner_self_eq_norm_sq, inner_upOp_eq_inner_downOp] at hnorm_sq
  cases m with
  | zero =>
    rw [downOp_upOp_zero, inner_smul_right, real_inner_self_eq_norm_sq] at hnorm_sq
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h0 : ‖g‖ ^ 2 = 0 := (mul_eq_zero.mp hnorm_sq).resolve_left hn_pos.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  | succ j =>
    have hsub := downOp_upOp_succ (n := n) (j := j) (by omega) g
    have hDU : downOp n (j + 1) (upOp n (j + 1) g) =
        upOp n j (downOp n j g) + ((n : ℝ) - 2 * ((j + 1 : ℕ) : ℝ)) • g := by
      rw [← hsub]; abel
    rw [hDU, inner_add_right, inner_smul_right, real_inner_comm (upOp n j _) g,
      inner_upOp_eq_inner_downOp, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at hnorm_sq
    have hcoeff : (0 : ℝ) < (n : ℝ) - 2 * ((j + 1 : ℕ) : ℝ) := by
      have : (2 * (j + 1) : ℝ) < (n : ℝ) := by exact_mod_cast hmn
      push_cast; linarith
    have h0 : ‖g‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖downOp n j g‖, sq_nonneg ‖g‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

/-- Surjectivity of `downOp n m` whenever `2 * m < n`. -/
private lemma surjective_downOp {n m : ℕ} (hmn : 2 * m < n) : Function.Surjective (downOp n m) := by
  rw [← LinearMap.range_eq_top]
  by_contra hne
  have hbot : (LinearMap.range (downOp n m))ᗮ ≠ ⊥ := by
    intro h
    have htop := congrArg Submodule.orthogonal h
    rw [Submodule.orthogonal_orthogonal, Submodule.bot_orthogonal_eq_top] at htop
    exact hne htop
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hUv : upOp n m v = 0 := by
    have h0 : inner ℝ (upOp n m v) (upOp n m v) = 0 := by
      rw [inner_upOp_eq_inner_downOp, real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hv_mem _ ⟨upOp n m v, rfl⟩
    exact inner_self_eq_zero.mp h0
  exact hv_ne (injective_upOp hmn (by rw [hUv, map_zero]))

/-- Type-casting linear equivalence between `KSubset n a` and `KSubset n b` when `a = b`. -/
private noncomputable def castSpace {n a b : ℕ} (h : a = b) :
    EuclideanSpace ℝ (KSubset n a) ≃ₗ[ℝ] EuclideanSpace ℝ (KSubset n b) where
  toFun v := WithLp.toLp 2 fun S ↦ v.ofLp ⟨S.val, S.property.trans h.symm⟩
  invFun w := WithLp.toLp 2 fun S ↦ w.ofLp ⟨S.val, S.property.trans h⟩
  left_inv _ := by ext S; rfl
  right_inv _ := by ext S; rfl
  map_add' _ _ := by ext S; rfl
  map_smul' _ _ := by ext S; rfl

/-- Iterated up-inclusion operator `U^{(d)} : V_ℓ →ₗ V_{ℓ + d}`. -/
private noncomputable def upIter (n ℓ : ℕ) :
    (d : ℕ) → EuclideanSpace ℝ (KSubset n ℓ) →ₗ[ℝ] EuclideanSpace ℝ (KSubset n (ℓ + d))
  | 0 => LinearMap.id
  | d + 1 => (upOp n (ℓ + d)).comp (upIter n ℓ d)

/-- `upIter n ℓ d` is injective whenever `2 * (ℓ + d) ≤ n`. -/
private lemma injective_upIter {n ℓ d : ℕ} (h : 2 * (ℓ + d) ≤ n) :
    Function.Injective (upIter n ℓ d) := by
  induction d with
  | zero => exact Function.injective_id
  | succ d ih =>
    have h1 : Function.Injective (upOp n (ℓ + d)) := injective_upOp (by omega)
    have h2 : Function.Injective (upIter n ℓ d) := ih (by omega)
    exact h1.comp h2

/-- Harmonic subspace `H_ℓ ≤ V_ℓ`: `⊤` for `ℓ = 0`, and `ker(D_{ℓ-1})` for `ℓ ≥ 1`. -/
private noncomputable def harmonicSubspace (n : ℕ) :
    (ℓ : ℕ) → Submodule ℝ (EuclideanSpace ℝ (KSubset n ℓ))
  | 0 => ⊤
  | j + 1 => LinearMap.ker (downOp n j)

/-- Exact dimension of `harmonicSubspace n ℓ` for `2 * ℓ ≤ n`. -/
private lemma finrank_harmonicSubspace {n ℓ : ℕ} (h : 2 * ℓ ≤ n) :
    Module.finrank ℝ (harmonicSubspace n ℓ) =
      if ℓ = 0 then 1 else n.choose ℓ - n.choose (ℓ - 1) := by
  cases ℓ with
  | zero =>
    simp only [↓reduceIte]
    have htop : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (KSubset n 0))) =
        Module.finrank ℝ (EuclideanSpace ℝ (KSubset n 0)) :=
      (Submodule.topEquiv : (⊤ : Submodule ℝ (EuclideanSpace ℝ (KSubset n 0))) ≃ₗ[ℝ] _).finrank_eq
    change Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (KSubset n 0))) = 1
    rw [htop, finrank_euclideanSpace, card_kSubset, Nat.choose_zero_right]
  | succ j =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hsurj : LinearMap.range (downOp n j) = ⊤ :=
      LinearMap.range_eq_top.mpr (surjective_downOp (by omega))
    have htop_dim : Module.finrank ℝ (LinearMap.range (downOp n j)) = n.choose j := by
      have heq : Module.finrank ℝ (LinearMap.range (downOp n j)) =
          Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (KSubset n j))) :=
        congrArg (fun S : Submodule ℝ _ ↦ Module.finrank ℝ S) hsurj
      have htop' : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (KSubset n j))) =
          Module.finrank ℝ (EuclideanSpace ℝ (KSubset n j)) := by
        exact (Submodule.topEquiv :
          (⊤ : Submodule ℝ (EuclideanSpace ℝ (KSubset n j))) ≃ₗ[ℝ] _).finrank_eq
      rw [heq, htop', finrank_euclideanSpace, card_kSubset]
    have hrn := LinearMap.finrank_range_add_finrank_ker (downOp n j)
    rw [htop_dim, finrank_euclideanSpace, card_kSubset] at hrn
    change Module.finrank ℝ (LinearMap.ker (downOp n j)) = n.choose (j + 1) - n.choose j
    omega

/-- Action of `D_{ℓ+d} ∘ U_{ℓ+d}` on `upIter n ℓ d f` for `f ∈ H_ℓ`. -/
private lemma downOp_upOp_upIter {n ℓ d : ℕ} (h : ℓ + d ≤ n)
    {f : EuclideanSpace ℝ (KSubset n ℓ)} (hf : f ∈ harmonicSubspace n ℓ) :
    downOp n (ℓ + d) (upOp n (ℓ + d) (upIter n ℓ d f)) =
      (((d + 1 : ℕ) : ℝ) * ((n : ℝ) - 2 * (ℓ : ℝ) - (d : ℝ))) • upIter n ℓ d f := by
  induction d with
  | zero =>
    simp only [upIter, LinearMap.id_apply, Nat.add_zero, Nat.cast_zero, zero_add, Nat.cast_one,
      one_mul, sub_zero]
    cases ℓ with
    | zero =>
      simpa using downOp_upOp_zero n f
    | succ j =>
      have hf0 : downOp n j f = 0 := LinearMap.mem_ker.mp hf
      have hcomm := downOp_upOp_succ (n := n) (j := j) (by omega) f
      rw [hf0, map_zero, sub_zero] at hcomm
      exact hcomm
  | succ d ih =>
    have hcomm := downOp_upOp_succ (n := n) (j := ℓ + d) (by omega) (upIter n ℓ (d + 1) f)
    have hstep : upIter n ℓ (d + 1) f = upOp n (ℓ + d) (upIter n ℓ d f) := rfl
    have hDU : downOp n (ℓ + (d + 1)) (upOp n (ℓ + (d + 1)) (upIter n ℓ (d + 1) f)) =
        upOp n (ℓ + d) (downOp n (ℓ + d) (upIter n ℓ (d + 1) f)) +
          ((n : ℝ) - 2 * ((ℓ + d + 1 : ℕ) : ℝ)) • upIter n ℓ (d + 1) f := by
      change downOp n ((ℓ + d) + 1) (upOp n ((ℓ + d) + 1) (upIter n ℓ (d + 1) f)) = _
      rw [← hcomm]; abel
    rw [hDU]
    conv_lhs => arg 1; rw [hstep, ih (by omega), map_smul]
    rw [← hstep, ← add_smul]
    congr 1
    push_cast
    ring

/-- Every vector in `upIter n ℓ (k - ℓ) (H_ℓ)` is a Laplacian eigenvector of `J(n, k)` with
eigenvalue `ℓ * (n + 1 - ℓ)`. -/
private lemma upIter_harmonic_mem_lapEigenspace {n k ℓ : ℕ} (hk : 1 ≤ k) (hℓk : ℓ ≤ k)
    (hkn : k ≤ n) {f : EuclideanSpace ℝ (KSubset n ℓ)} (hf : f ∈ harmonicSubspace n ℓ) :
    castSpace (Nat.add_sub_of_le hℓk) (upIter n ℓ (k - ℓ) f) ∈
      (johnsonGraph n k).lapEuclideanEigenspace ((ℓ * (n + 1 - ℓ) : ℕ) : ℝ) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [SimpleGraph.mem_lapEuclideanEigenspace_iff, lapMatrix_johnsonGraph_mulVec hkn]
  by_cases htop : ℓ = j + 1
  · subst htop
    have h0 : ∀ (m : ℕ) (hm : m = 0) (hadd : j + 1 + m = j + 1),
        castSpace hadd (upIter n (j + 1) m f) = f := by
      intro m hm hadd; subst hm; ext S; rfl
    rw [h0 (j + 1 - (j + 1)) (Nat.sub_self _) (Nat.add_sub_of_le hℓk)]
    have hf0 : downOp n j f = 0 := LinearMap.mem_ker.mp hf
    rw [hf0, map_zero, sub_zero]
    have hnat : (j + 1) * (n - j) = (j + 1) * (n + 1 - (j + 1)) := by congr 1; omega
    rw [hnat]
    rfl
  · set d : ℕ := j - ℓ
    have hkd : j + 1 - ℓ = d + 1 := by omega
    have hgoal : ∀ (m : ℕ) (hm : ℓ + (d + 1) = m + 1) (hmn : m + 1 ≤ n),
        ((((m + 1) * (n - m) : ℕ) : ℝ) • castSpace hm (upIter n ℓ (d + 1) f) -
          upOp n m (downOp n m (castSpace hm (upIter n ℓ (d + 1) f)))).ofLp =
        ((ℓ * (n + 1 - ℓ) : ℕ) : ℝ) • (castSpace hm (upIter n ℓ (d + 1) f)).ofLp := by
      intro m hm hmn
      have hmj : m = ℓ + d := by omega
      subst hmj
      have hcast_id : castSpace hm (upIter n ℓ (d + 1) f) = upIter n ℓ (d + 1) f := by
        ext S; rfl
      rw [hcast_id]
      change ((((ℓ + d + 1) * (n - (ℓ + d)) : ℕ) : ℝ) • upOp n (ℓ + d) (upIter n ℓ d f) -
        upOp n (ℓ + d) (downOp n (ℓ + d) (upOp n (ℓ + d) (upIter n ℓ d f)))).ofLp = _
      rw [downOp_upOp_upIter (by omega) hf, map_smul, ← sub_smul, WithLp.ofLp_smul]
      congr 1
      have h1 : ((n - (ℓ + d) : ℕ) : ℝ) = (n : ℝ) - ((ℓ + d : ℕ) : ℝ) :=
        Nat.cast_sub (by omega)
      have h2 : ((n + 1 - ℓ : ℕ) : ℝ) = (n : ℝ) + 1 - (ℓ : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      push_cast [h1, h2]
      ring
    have he_eq : ∀ (r : ℕ) (hr : r = d + 1) (hadd : ℓ + r = j + 1),
        castSpace hadd (upIter n ℓ r f) =
          castSpace (by omega : ℓ + (d + 1) = j + 1) (upIter n ℓ (d + 1) f) := by
      intro r hr hadd; subst hr; ext S; rfl
    rw [he_eq (j + 1 - ℓ) hkd (Nat.add_sub_of_le hℓk)]
    exact hgoal j (by omega) hkn

/-- **Exact Laplacian Spectrum of `J(n, k)` (`main.tex:373`, Brouwer–Haemers)**:
For `1 ≤ k` and `2 * k ≤ n`, all Laplacian eigenvalues of `J(n, k)` are integers of the form
`μ_ℓ = ℓ * (n + 1 - ℓ)` (`0 ≤ ℓ ≤ k`), with exact multiplicity `1` for `ℓ = 0` and
`n.choose ℓ - n.choose (ℓ - 1)` for `1 ≤ ℓ ≤ k`. -/
theorem lapMatrix_johnsonGraph_eigenvalues {n k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n) :
    ∃ lam : KSubset n k → ℤ,
      (∀ i, ((johnsonGraph n k).isHermitian_lapMatrix ℝ).eigenvalues i = (lam i : ℝ)) ∧
      (∀ i, ∃ ℓ ≤ k, lam i = ((ℓ * (n + 1 - ℓ) : ℕ) : ℤ)) ∧
      ∀ ℓ ≤ k,
        (Finset.univ.filter fun i : KSubset n k ↦ lam i = ((ℓ * (n + 1 - ℓ) : ℕ) : ℤ)).card =
          if ℓ = 0 then 1 else n.choose ℓ - n.choose (ℓ - 1) := by
  let G := johnsonGraph n k
  let hL := G.isHermitian_lapMatrix ℝ
  let μ : ℕ → ℕ := fun ℓ ↦ ℓ * (n + 1 - ℓ)
  have hμ_strict : ∀ ℓ₁ ℓ₂, ℓ₁ < ℓ₂ → ℓ₂ ≤ k → μ ℓ₁ < μ ℓ₂ := by
    intro ℓ₁ ℓ₂ hlt hle
    have h1 : ℓ₁ + ℓ₂ < n + 1 := by omega
    have hdiff : ((μ ℓ₂ : ℤ) - (μ ℓ₁ : ℤ)) =
        ((ℓ₂ : ℤ) - (ℓ₁ : ℤ)) * (((n + 1 : ℕ) : ℤ) - (ℓ₁ : ℤ) - (ℓ₂ : ℤ)) := by
      simp only [μ]
      have ha : ((n + 1 - ℓ₁ : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) - (ℓ₁ : ℤ) := Int.ofNat_sub (by omega)
      have hb : ((n + 1 - ℓ₂ : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) - (ℓ₂ : ℤ) := Int.ofNat_sub (by omega)
      push_cast [ha, hb]
      ring
    have hpos : (0 : ℤ) < (μ ℓ₂ : ℤ) - (μ ℓ₁ : ℤ) := by
      rw [hdiff]
      exact mul_pos (by omega) (by omega)
    omega
  have hμ_inj : ∀ ℓ₁ ℓ₂, ℓ₁ ≤ k → ℓ₂ ≤ k → μ ℓ₁ = μ ℓ₂ → ℓ₁ = ℓ₂ := by
    intro ℓ₁ ℓ₂ h1 h2 heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hμ_strict ℓ₁ ℓ₂ hlt h2).ne heq
    · exact (hμ_strict ℓ₂ ℓ₁ hgt h1).ne heq.symm
  -- Lower bound on `finrank (G.lapEuclideanEigenspace (μ ℓ))` from `upIter (H_ℓ)`.
  have hfin_ge : ∀ ℓ ≤ k,
      (if ℓ = 0 then 1 else n.choose ℓ - n.choose (ℓ - 1)) ≤
        Module.finrank ℝ (G.lapEuclideanEigenspace ((μ ℓ : ℕ) : ℝ)) := by
    intro ℓ hℓk
    let T : EuclideanSpace ℝ (KSubset n ℓ) →ₗ[ℝ] EuclideanSpace ℝ (KSubset n k) :=
      (castSpace (Nat.add_sub_of_le hℓk)).toLinearMap.comp (upIter n ℓ (k - ℓ))
    have hT_inj : Function.Injective T :=
      (castSpace (Nat.add_sub_of_le hℓk)).injective.comp
        (injective_upIter (n := n) (ℓ := ℓ) (d := k - ℓ) (by omega))
    have hsub : (harmonicSubspace n ℓ).map T ≤ G.lapEuclideanEigenspace ((μ ℓ : ℕ) : ℝ) := by
      rintro _ ⟨f, hf, rfl⟩
      exact upIter_harmonic_mem_lapEigenspace hk hℓk (by omega) hf
    have hdim_map : Module.finrank ℝ ((harmonicSubspace n ℓ).map T) =
        if ℓ = 0 then 1 else n.choose ℓ - n.choose (ℓ - 1) := by
      rw [← (Submodule.equivMapOfInjective T hT_inj (harmonicSubspace n ℓ)).finrank_eq,
        finrank_harmonicSubspace (by omega)]
    rw [← hdim_map]
    exact Submodule.finrank_mono hsub
  -- Express each `finrank (G.lapEuclideanEigenspace r)` as the count of `hL.eigenvalues i = r`.
  have hfin_eq_card : ∀ r : ℝ,
      Module.finrank ℝ (G.lapEuclideanEigenspace r) =
        (Finset.univ.filter fun i : KSubset n k ↦ hL.eigenvalues i = r).card := by
    intro r
    rw [G.finrank_lapEuclideanEigenspace_eq_count_roots, hL.roots_charpoly_eq_eigenvalues,
      Multiset.count_map]
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Finset.card_def]
    exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)
  -- Sum of multiplicities over `ℓ ∈ range (k + 1)` telescopes to `n.choose k = card (KSubset n k)`.
  have htele : ∑ ℓ ∈ Finset.range (k + 1), (if ℓ = 0 then 1 else n.choose ℓ - n.choose (ℓ - 1)) =
      n.choose k := by
    have hmono : ∀ j < k, n.choose j ≤ n.choose (j + 1) := by
      intro j hj
      have hsucc := Nat.choose_succ_right_eq n j
      have : j + 1 ≤ n - j := by omega
      nlinarith
    have hrec : ∀ m ≤ k,
        ∑ ℓ ∈ Finset.range (m + 1), (if ℓ = 0 then 1 else n.choose ℓ - n.choose (ℓ - 1)) =
          n.choose m := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ih (by omega)]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hle := hmono m (by omega)
        omega
    exact hrec k le_rfl
  -- The filtered sets `S_ℓ = { i | eigenvalues i = μ ℓ }` are pairwise disjoint.
  let S : ℕ → Finset (KSubset n k) := fun ℓ ↦
    Finset.univ.filter fun i : KSubset n k ↦ hL.eigenvalues i = ((μ ℓ : ℕ) : ℝ)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (k + 1)) : Set ℕ) S := by
    intro ℓ₁ h1 ℓ₂ h2 hne
    rw [Finset.mem_coe, Finset.mem_range] at h1 h2
    refine Finset.disjoint_filter.mpr fun i _ ha hb ↦ ?_
    have heq : ((μ ℓ₁ : ℕ) : ℝ) = ((μ ℓ₂ : ℕ) : ℝ) := ha.symm.trans hb
    exact hne (hμ_inj ℓ₁ ℓ₂ (by omega) (by omega) (Nat.cast_injective heq))
  have hsum_le : ∑ ℓ ∈ Finset.range (k + 1), (S ℓ).card ≤ n.choose k := by
    rw [← Finset.card_biUnion hdisj, ← card_kSubset n k]
    exact Finset.card_le_univ _
  have hsum_ge : n.choose k ≤ ∑ ℓ ∈ Finset.range (k + 1), (S ℓ).card := by
    rw [← htele]
    refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
    rw [Finset.mem_range] at hℓ
    rw [← hfin_eq_card]
    exact hfin_ge ℓ (by omega)
  have hcard_eq : ∀ ℓ ≤ k, (S ℓ).card = if ℓ = 0 then 1 else n.choose ℓ - n.choose (ℓ - 1) := by
    intro ℓ hℓ
    have hge_all : ∀ j ∈ Finset.range (k + 1),
        (if j = 0 then 1 else n.choose j - n.choose (j - 1)) ≤ (S j).card := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [← hfin_eq_card]
      exact hfin_ge j (by omega)
    have hsum_eq : ∑ j ∈ Finset.range (k + 1), (S j).card =
        ∑ j ∈ Finset.range (k + 1), (if j = 0 then 1 else n.choose j - n.choose (j - 1)) := by
      rw [htele]; omega
    exact (Finset.sum_eq_sum_iff_of_le hge_all).mp hsum_eq.symm ℓ
      (Finset.mem_range.mpr (by omega)) |>.symm
  -- Hence `biUnion S = Finset.univ`, so every eigenvalue equals some `μ ℓ`.
  have huniv : (Finset.range (k + 1)).biUnion S = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_biUnion hdisj, card_kSubset]
    omega
  have hall_mem : ∀ i : KSubset n k, ∃ ℓ ≤ k, hL.eigenvalues i = ((μ ℓ : ℕ) : ℝ) := by
    intro i
    have hi : i ∈ (Finset.range (k + 1)).biUnion S := by rw [huniv]; exact Finset.mem_univ i
    obtain ⟨ℓ, hℓ, hiS⟩ := Finset.mem_biUnion.mp hi
    exact ⟨ℓ, by rw [Finset.mem_range] at hℓ; omega, (Finset.mem_filter.mp hiS).2⟩
  classical
  let lam : KSubset n k → ℤ := fun i ↦ ((μ (Classical.choose (hall_mem i)) : ℕ) : ℤ)
  have hlam : ∀ i, hL.eigenvalues i = (lam i : ℝ) := fun i ↦ by
    simp only [lam, Int.cast_natCast]
    exact (Classical.choose_spec (hall_mem i)).2
  refine ⟨lam, hlam, fun i ↦ ⟨Classical.choose (hall_mem i),
    (Classical.choose_spec (hall_mem i)).1, rfl⟩, fun ℓ hℓ ↦ ?_⟩
  have hfilt : (Finset.univ.filter fun i : KSubset n k ↦ lam i = ((μ ℓ : ℕ) : ℤ)) = S ℓ := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hlam i]
    exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
  rw [hfilt]
  exact hcard_eq ℓ hℓ

end JohnsonSpectrum

/-! ### 3. Telescoping Split Separation and Theorem 2 -/

section Theorem2

/-- Local re-export of decidable adjacency for `johnsonGraph n k` in the Theorem 2 section. -/
local instance instDecidableRelJohnsonGraph'' (n k : ℕ) :
    DecidableRel (johnsonGraph n k).Adj :=
  instDecidableRelJohnsonGraph n k

/-- **Theorem 2 (`\label{th2}`, `main.tex:368-375`)**:
For every fixed positive integer `k ≥ 1`, there exist a constant `C > 0` (`C = 5 ^ k / 2`) and a
threshold `n₀` (`n₀ = 6 * k`) such that for every `n ≥ n₀`, there exist marked-vertex-independent
parameters `(p, γ, θ, t)` with `p ≤ C * √(n.choose k)` such that the alternating quantum walk
search `altSearchProd` on the Johnson graph `J(n, k)` deterministically finds every marked vertex
`m : KSubset n k` from `|s⟩` with measurement probability `1`. -/
theorem theorem2_johnsonGraph {k : ℕ} (hk : 1 ≤ k) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ {n : ℕ}, n₀ ≤ n →
      ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
        (p : ℝ) ≤ C * Real.sqrt ((n.choose k : ℕ) : ℝ) ∧
        ∀ m : KSubset n k,
          let ψ := Matrix.toEuclideanLin
            (altSearchProd ((johnsonGraph n k).lapMatrix ℂ) m θ t) (uniformState (KSubset n k))
          ket m = Complex.exp (-Complex.I * (γ : ℂ)) • ψ ∧ measureProb ψ {m} = 1 := by
  refine ⟨(5 : ℝ) ^ k / 2, 6 * k, by positivity, fun {n} hn ↦ ?_⟩
  obtain ⟨lam, hlam, hmem, hmult⟩ :=
    lapMatrix_johnsonGraph_eigenvalues (n := n) (k := k) hk (by omega)
  let μ : ℕ → ℤ := fun ℓ ↦ ((ℓ * (n + 1 - ℓ) : ℕ) : ℤ)
  have hμ_inj : ∀ ℓ₁ ℓ₂, ℓ₁ ≤ k → ℓ₂ ≤ k → μ ℓ₁ = μ ℓ₂ → ℓ₁ = ℓ₂ := by
    intro ℓ₁ ℓ₂ h1 h2 heq
    have hnat : ℓ₁ * (n + 1 - ℓ₁) = ℓ₂ * (n + 1 - ℓ₂) := by
      dsimp only [μ] at heq; exact_mod_cast heq
    by_contra hne
    wlog hlt : ℓ₁ < ℓ₂ generalizing ℓ₁ ℓ₂
    · exact this ℓ₂ ℓ₁ h2 h1 heq.symm hnat.symm (Ne.symm hne) (by omega)
    have hdiff : ((ℓ₂ * (n + 1 - ℓ₂) : ℕ) : ℤ) - ((ℓ₁ * (n + 1 - ℓ₁) : ℕ) : ℤ) =
        ((ℓ₂ : ℤ) - (ℓ₁ : ℤ)) * (((n + 1 : ℕ) : ℤ) - (ℓ₁ : ℤ) - (ℓ₂ : ℤ)) := by
      have ha : ((n + 1 - ℓ₁ : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) - (ℓ₁ : ℤ) := Int.ofNat_sub (by omega)
      have hb : ((n + 1 - ℓ₂ : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) - (ℓ₂ : ℤ) := Int.ofNat_sub (by omega)
      push_cast [ha, hb]; ring
    have hpos : (0 : ℤ) < ((ℓ₂ * (n + 1 - ℓ₂) : ℕ) : ℤ) - ((ℓ₁ * (n + 1 - ℓ₁) : ℕ) : ℤ) := by
      rw [hdiff]; exact mul_pos (by omega) (by omega)
    omega
  -- Depth bound `spectralDepth lam ≤ k`.
  have h0_ex : ∃ i : KSubset n k, lam i = 0 := by
    have hc := hmult 0 (Nat.zero_le k)
    simp only [zero_mul, Nat.cast_zero, ↓reduceIte] at hc
    have hpos : 0 < (Finset.univ.filter fun i ↦ lam i = 0).card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  have hd_le : spectralDepth lam ≤ k := by
    have hlt := spectralDepth_lt_card_image lam h0_ex
    have himg : (Finset.univ.image lam) ⊆ (Finset.range (k + 1)).image μ := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨ℓ, hℓ, hli⟩ := hmem i
      exact Finset.mem_image.mpr ⟨ℓ, Finset.mem_range.mpr (by omega), hli.symm⟩
    have hcard : (Finset.univ.image lam).card ≤ k + 1 :=
      le_trans (Finset.card_le_card himg)
        (le_trans Finset.card_image_le (by rw [Finset.card_range]))
    omega
  -- Helper: cardinality of any eigen-level set `S` closed under equal eigenvalues equals
  -- `∑_{ℓ ∈ I} m_ℓ`.
  let m : ℕ → ℕ := fun ℓ ↦ if ℓ = 0 then 1 else n.choose ℓ - n.choose (ℓ - 1)
  have hsum_m : ∀ j ≤ k, ∑ ℓ ∈ Finset.range (j + 1), m ℓ = n.choose j := by
    intro j
    induction j with
    | zero => intro _; simp [m]
    | succ j ih =>
      intro hj
      rw [Finset.sum_range_succ, ih (by omega)]
      simp only [m, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hle : n.choose j ≤ n.choose (j + 1) := by
        have hsucc := Nat.choose_succ_right_eq n j
        have : j + 1 ≤ n - j := by omega
        nlinarith
      omega
  -- Dominant top-multiplicity inequality for `n ≥ 6k`: for `1 ≤ j ≤ k`, `m j ≥ 4 * C(n, j - 1)`.
  have hm_dom : ∀ j, 1 ≤ j → j ≤ k → 4 * n.choose (j - 1) ≤ m j := by
    intro j hj1 hjk
    simp only [m, show j ≠ 0 by omega, ↓reduceIte]
    have hsucc := Nat.choose_succ_right_eq n (j - 1)
    have hsub : j - 1 + 1 = j := by omega
    rw [hsub] at hsucc
    have h5 : 5 * j ≤ n - (j - 1) := by omega
    have hmul : 5 * j * n.choose (j - 1) ≤ j * n.choose j := by
      rw [mul_comm j (n.choose j), hsucc]
      have : (n - (j - 1)) * n.choose (j - 1) = n.choose (j - 1) * (n - (j - 1)) := mul_comm _ _
      nlinarith
    have h5le : 5 * n.choose (j - 1) ≤ n.choose j := by
      nlinarith
    omega
  -- Helper: express `card S` for any `lam`-saturated `S : Finset (KSubset n k)` via its index set
  -- `I ⊆ range (k + 1)`.
  classical
  let idxSet : Finset (KSubset n k) → Finset ℕ := fun S ↦
    (Finset.range (k + 1)).filter fun ℓ ↦ ∃ i ∈ S, lam i = μ ℓ
  have hcard_of_sat : ∀ (S : Finset (KSubset n k)),
      (∀ i₁ i₂, lam i₁ = lam i₂ → (i₁ ∈ S ↔ i₂ ∈ S)) →
      S.card = ∑ ℓ ∈ idxSet S, m ℓ := by
    intro S hsat
    let fib : ℕ → Finset (KSubset n k) := fun ℓ ↦ Finset.univ.filter fun i ↦ lam i = μ ℓ
    have hdisj : Set.PairwiseDisjoint (↑(idxSet S) : Set ℕ) fib := by
      intro ℓ₁ h1 ℓ₂ h2 hne
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at h1 h2
      refine Finset.disjoint_filter.mpr fun i _ ha hb ↦
        hne (hμ_inj ℓ₁ ℓ₂ (by omega) (by omega) (ha.symm.trans hb))
    have hS_eq : S = (idxSet S).biUnion fib := by
      ext i
      simp only [Finset.mem_biUnion, idxSet, fib, Finset.mem_filter, Finset.mem_range,
        Finset.mem_univ, true_and]
      constructor
      · intro hiS
        obtain ⟨ℓ, hℓ, hli⟩ := hmem i
        exact ⟨ℓ, ⟨by omega, ⟨i, hiS, hli⟩⟩, hli⟩
      · rintro ⟨ℓ, ⟨_, ⟨i', hi'S, hli'⟩⟩, hli⟩
        exact (hsat i' i (hli'.trans hli.symm)).mp hi'S
    conv_lhs => rw [hS_eq]
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓk : ℓ ≤ k := by
      have := (Finset.mem_filter.mp hℓ).1
      rw [Finset.mem_range] at this; omega
    exact hmult ℓ hℓk
  -- Every `lambdaIdx lam r` is `lam`-saturated.
  have hsat_lambdaIdx : ∀ r i₁ i₂, lam i₁ = lam i₂ →
      (i₁ ∈ lambdaIdx lam r ↔ i₂ ∈ lambdaIdx lam r) := by
    intro r
    induction r with
    | zero => intro i₁ i₂ _; simp [lambdaIdx_zero]
    | succ r ih =>
      intro i₁ i₂ h
      simp only [lambdaIdx_succ, Finset.mem_filter, h, ih i₁ i₂ h]
  -- Prove the separated-split condition for every `r < spectralDepth lam`.
  have hsep : ∀ r < spectralDepth lam,
      4 * (lambdaIdx lam (r + 1)).card ≤ (lambdaIdx lam r).card ∨
      3 * (lambdaIdx lam r).card ≤ 4 * (lambdaIdx lam (r + 1)).card ∨
      (r + 1 = spectralDepth lam ∧ 2 * (lambdaIdx lam (r + 1)).card = (lambdaIdx lam r).card) := by
    intro r hr
    let I_r := idxSet (lambdaIdx lam r)
    let I_r1 := idxSet (lambdaIdx lam (r + 1))
    have hsubI : I_r1 ⊆ I_r := by
      intro ℓ hℓ
      rw [Finset.mem_filter] at hℓ ⊢
      obtain ⟨hℓr, i, hi, hli⟩ := hℓ
      exact ⟨hℓr, i, lambdaIdx_succ_subset lam r hi, hli⟩
    have hcard_r : (lambdaIdx lam r).card = ∑ ℓ ∈ I_r, m ℓ :=
      hcard_of_sat (lambdaIdx lam r) (hsat_lambdaIdx r)
    have hcard_r1 : (lambdaIdx lam (r + 1)).card = ∑ ℓ ∈ I_r1, m ℓ :=
      hcard_of_sat (lambdaIdx lam (r + 1)) (hsat_lambdaIdx (r + 1))
    obtain ⟨i_nz, hi_nz, hne0⟩ := exists_nonzero_of_lt_spectralDepth lam hr
    obtain ⟨ℓ_nz, hℓ_nz_le, hℓ_nz_eq⟩ := hmem i_nz
    have hℓ_nz_pos : 1 ≤ ℓ_nz := by
      by_contra h0
      have hℓ0 : ℓ_nz = 0 := by omega
      subst hℓ0
      simp only [zero_mul, Nat.cast_zero] at hℓ_nz_eq
      exact hne0 hℓ_nz_eq
    have hIr_ne : I_r.Nonempty :=
      ⟨ℓ_nz, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), i_nz, hi_nz, hℓ_nz_eq⟩⟩
    let j : ℕ := I_r.max' hIr_ne
    have hj_mem : j ∈ I_r := Finset.max'_mem I_r hIr_ne
    have hj_le_k : j ≤ k := by
      have := (Finset.mem_filter.mp hj_mem).1
      rw [Finset.mem_range] at this; omega
    have hj_ge1 : 1 ≤ j := by
      have hle : ℓ_nz ≤ j := Finset.le_max' I_r ℓ_nz
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), i_nz, hi_nz, hℓ_nz_eq⟩)
      omega
    have hIr_erase_sub : I_r.erase j ⊆ Finset.range j := by
      intro ℓ hℓ
      rw [Finset.mem_range]
      have hne : ℓ ≠ j := (Finset.mem_erase.mp hℓ).1
      have hle : ℓ ≤ j := Finset.le_max' I_r ℓ (Finset.mem_erase.mp hℓ).2
      omega
    have hsum_rest : ∑ ℓ ∈ I_r.erase j, m ℓ ≤ n.choose (j - 1) := by
      have h1 : ∑ ℓ ∈ I_r.erase j, m ℓ ≤ ∑ ℓ ∈ Finset.range j, m ℓ :=
        Finset.sum_le_sum_of_subset hIr_erase_sub
      have h2 : Finset.range j = Finset.range ((j - 1) + 1) := by congr 1; omega
      rw [h2, hsum_m (j - 1) (by omega)] at h1
      exact h1
    have hdom := hm_dom j hj_ge1 hj_le_k
    have hsplit_r : ∑ ℓ ∈ I_r, m ℓ = m j + ∑ ℓ ∈ I_r.erase j, m ℓ :=
      (Finset.add_sum_erase I_r m hj_mem).symm
    by_cases hj1 : j ∈ I_r1
    · right; left
      have hle_diff : ∑ ℓ ∈ I_r \ I_r1, m ℓ ≤ ∑ ℓ ∈ I_r.erase j, m ℓ := by
        refine Finset.sum_le_sum_of_subset fun ℓ hℓ ↦ ?_
        rw [Finset.mem_sdiff] at hℓ
        exact Finset.mem_erase.mpr ⟨fun heq ↦ hℓ.2 (heq ▸ hj1), hℓ.1⟩
      have hmj_le : m j ≤ ∑ ℓ ∈ I_r1, m ℓ := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj1
      have hunion : ∑ ℓ ∈ I_r, m ℓ = (∑ ℓ ∈ I_r1, m ℓ) + ∑ ℓ ∈ I_r \ I_r1, m ℓ := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsubI]
      rw [hcard_r, hcard_r1]
      omega
    · left
      have hsub_er : I_r1 ⊆ I_r.erase j := fun ℓ hℓ ↦
        Finset.mem_erase.mpr ⟨fun heq ↦ hj1 (heq ▸ hℓ), hsubI hℓ⟩
      have hle_r1 : ∑ ℓ ∈ I_r1, m ℓ ≤ ∑ ℓ ∈ I_r.erase j, m ℓ :=
        Finset.sum_le_sum_of_subset hsub_er
      rw [hcard_r, hcard_r1, hsplit_r]
      omega
  obtain ⟨p, γ, θ, t, hp, hsearch⟩ := theorem1_search_of_separated_splits
    (connected_johnsonGraph (by omega)) (isVertexTransitive_johnsonGraph n k) hlam hsep
  rw [card_kSubset] at hp
  have hpow_le : (5 : ℝ) ^ (spectralDepth lam) ≤ (5 : ℝ) ^ k :=
    pow_le_pow_right₀ (by norm_num) hd_le
  have hC_le : (5 : ℝ) ^ (spectralDepth lam) / 2 * Real.sqrt ((n.choose k : ℕ) : ℝ) ≤
      (5 : ℝ) ^ k / 2 * Real.sqrt ((n.choose k : ℕ) : ℝ) := by
    have hdiv : (5 : ℝ) ^ (spectralDepth lam) / 2 ≤ (5 : ℝ) ^ k / 2 := by linarith
    exact mul_le_mul_of_nonneg_right hdiv (Real.sqrt_nonneg _)
  exact ⟨p, γ, θ, t, le_trans hp hC_le, hsearch⟩

end Theorem2

end Papers.arxiv_2307_16133
