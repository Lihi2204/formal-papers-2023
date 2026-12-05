module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cohen-Addad, Chenglin Fan, Suprovat
   Ghoshal, Euiwoong Lee, Arnaud de Mesmay, Alantha Newman, Tony Chang Wang, "A PTAS for
   $\ell_0$-Low Rank Approximation: Solving Dense CSPs over Reals", arXiv:2311.00892,
   https://arxiv.org/abs/2311.00892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00892.Defs
public import Papers.arxiv_2311_00892.KovariSosTuran
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine Helly Theorem and Supercore Reduction (`main.tex` §3)

Formalizes Section 3 and Proposition `prop:maxptas-blackbox` of `arXiv:2311.00892`:

## Main results

* `helly_affineSubspace` and `exists_subfamily_same_inf_affine`: Helly's theorem for affine
  subspaces of `ℝ^k` (`≤ k + 1`-consistency implies global consistency) and exact `≤ k`-subfamily
  reduction for nonempty affine intersections, plus `not_helly_affineSubspace_of_le_rank`
  witnessing why auxiliary cores must cover `≤ k + 1` pieces rather than `≤ k`.
* `exists_supercore_near_opt`: Proposition `P:supercore` (`main.tex:718–849`) — existence of a
  bounded-size supercore `sc` whose solution and alphabets extend to an `(ε / 2)`-additive
  approximation for Restricted $\ell_0$-Low Rank Approximation on any submatrix.
* `exists_restricted_alphabet_family`: Proposition `prop:maxptas-blackbox` (`main.tex:1181–1204`) —
  uniform family of `X` constant-size (`≤ t`) alphabets simultaneously covering all submatrices.
* `dense_bipartite_max2csp_additive_approx`: sample-and-greedy additive PTAS for dense bipartite
  Max-2-CSP on bounded alphabets (`main.tex:696, 728`).
* `exists_additive_l0_approx`: Theorem `thm:additive` (`main.tex:230–232, 641`) — `ε`-additive
  approximation for $\ell_0$-Low Rank Approximation via supercore alphabets and dense Max-2-CSP.
-/

public section

namespace Papers.arxiv_2311_00892

open Finset Matrix
open scoped BigOperators

/-! ### Combinatorial and linear-algebraic helpers -/

/-- The number of subsets of `S` of cardinality at most `k` is at most `(S.card + 1) ^ k`. -/
theorem card_powerset_le_card {α : Type*} (S : Finset α) (k : ℕ) :
    (S.powerset.filter fun I => I.card ≤ k).card ≤ (S.card + 1) ^ k := by
  classical
  induction k with
  | zero =>
    have hsub : (S.powerset.filter fun I => I.card ≤ 0) ⊆ {∅} := by
      intro I hI
      rw [Finset.mem_singleton]
      exact Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero (Finset.mem_filter.1 hI).2)
    simpa using Finset.card_le_card hsub
  | succ m ih =>
    let prev := S.powerset.filter fun I => I.card ≤ m
    let g : Option {x : α // x ∈ S} × Finset α → Finset α :=
      fun p => match p.1 with
        | none => p.2
        | some x => insert x.1 p.2
    have hsub : (S.powerset.filter fun I => I.card ≤ m + 1) ⊆
        ((Finset.univ : Finset (Option {x : α // x ∈ S})) ×ˢ prev).image g := by
      intro I hI
      obtain ⟨hIpow, hIcard⟩ := Finset.mem_filter.1 hI
      have hIS : I ⊆ S := Finset.mem_powerset.1 hIpow
      rcases I.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · refine Finset.mem_image.2 ⟨(none, ∅), Finset.mem_product.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.empty_subset _), Nat.zero_le _⟩
      · refine Finset.mem_image.2
          ⟨(some ⟨x, hIS hx⟩, I.erase x), Finset.mem_product.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans hIS),
            ?_⟩
          have hce := Finset.card_erase_of_mem hx
          dsimp only
          omega
        · exact Finset.insert_erase hx
    calc (S.powerset.filter fun I => I.card ≤ m + 1).card
        ≤ (((Finset.univ : Finset (Option {x : α // x ∈ S})) ×ˢ prev).image g).card :=
          Finset.card_le_card hsub
      _ ≤ ((Finset.univ : Finset (Option {x : α // x ∈ S})) ×ˢ prev).card := Finset.card_image_le
      _ = (S.card + 1) * prev.card := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_option, Fintype.card_coe]
      _ ≤ (S.card + 1) * (S.card + 1) ^ m := Nat.mul_le_mul_left _ ih
      _ = (S.card + 1) ^ (m + 1) := by rw [pow_succ']

/-- If `I` is linearly independent under `v` while `insert a I` is linearly dependent, then
`v a` lies in `span(v(I))`. -/
theorem memSpanSubset_of_indep_of_not_indep_insert {α : Type*} [DecidableEq α] {k : ℕ}
    {v : α → Fin k → ℝ} {I : Finset α} {a : α}
    (hI : IsIndepSubset v I) (hdep : ¬ IsIndepSubset v (insert a I)) :
    MemSpanSubset v I (v a) := by
  by_cases ha : a ∈ I
  · rw [memSpanSubset_iff]
    exact Submodule.subset_span ⟨a, ha, rfl⟩
  · rw [isIndepSubset_iff, Fintype.linearIndependent_iff] at hI hdep
    push Not at hdep
    obtain ⟨c, hsum, x₀, hx₀⟩ := hdep
    let aSub : (insert a I : Finset α) := ⟨a, Finset.mem_insert_self a I⟩
    have hca : c aSub ≠ 0 := by
      intro hzero
      have hsumI : ∑ x : I, c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • v x.1 = 0 := by
        have h1 : c aSub • v aSub.1 +
            ∑ x ∈ Finset.univ.erase aSub, c x • v x.1 = 0 := by
          rw [Finset.add_sum_erase Finset.univ (fun x : (insert a I : Finset α) => c x • v x.1)
            (Finset.mem_univ aSub)]
          exact hsum
        rw [hzero, zero_smul, zero_add] at h1
        rw [← h1]
        refine Finset.sum_bij (fun x _ => ⟨x.1, Finset.mem_insert_of_mem x.2⟩) ?_ ?_ ?_ ?_
        · intro x _
          refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
          intro heq
          have hxa : x.1 = a := congrArg Subtype.val heq
          exact ha (hxa ▸ x.2)
        · intro x₁ _ x₂ _ h
          exact Subtype.ext (Subtype.mk.inj h)
        · intro y hy
          have hne : y.1 ≠ a := fun h => (Finset.mem_erase.1 hy).1 (Subtype.ext h)
          have hyI : y.1 ∈ I := (Finset.mem_insert.1 y.2).resolve_left hne
          exact ⟨⟨y.1, hyI⟩, Finset.mem_univ _, Subtype.ext rfl⟩
        · intro _ _; rfl
      have hall := hI (fun x : I => c ⟨x.1, Finset.mem_insert_of_mem x.2⟩) hsumI
      rcases Finset.mem_insert.1 x₀.2 with hxa | hxI
      · exact hx₀ (by convert hzero; exact Subtype.ext hxa)
      · exact hx₀ (by convert hall ⟨x₀.1, hxI⟩)
    have h1 : c aSub • v a + ∑ x ∈ Finset.univ.erase aSub, c x • v x.1 = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun x : (insert a I : Finset α) => c x • v x.1)
        (Finset.mem_univ aSub)]
      exact hsum
    have hva : v a = ∑ x ∈ Finset.univ.erase aSub, (-(c x / c aSub)) • v x.1 := by
      have h2 : c aSub • v a = - ∑ x ∈ Finset.univ.erase aSub, c x • v x.1 :=
        eq_neg_of_add_eq_zero_left h1
      calc v a = (c aSub)⁻¹ • (c aSub • v a) := by rw [inv_smul_smul₀ hca]
        _ = (c aSub)⁻¹ • (- ∑ x ∈ Finset.univ.erase aSub, c x • v x.1) := by rw [h2]
        _ = ∑ x ∈ Finset.univ.erase aSub, (-(c x / c aSub)) • v x.1 := by
            rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [smul_smul, ← neg_smul]; congr 1; ring
    rw [memSpanSubset_iff, hva]
    refine Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hne : x.1 ≠ a := fun h => (Finset.mem_erase.1 hx).1 (Subtype.ext h)
    exact ⟨x.1, (Finset.mem_insert.1 x.2).resolve_left hne, rfl⟩

/-- Span membership transfers across two realizations of the same matroid on a ground set `S`. -/
private theorem memSpanSubset_transfer_of_same_matroid {α : Type*} {k : ℕ}
    {uStar uS : α → Fin k → ℝ} {S I : Finset α} {a : α}
    (hIS : I ⊆ S) (haS : a ∈ S)
    (hmat : ∀ K ⊆ S, IsIndepSubset uS K ↔ IsIndepSubset uStar K)
    (hIindep : IsIndepSubset uStar I) (hspan : MemSpanSubset uStar I (uStar a)) :
    MemSpanSubset uS I (uS a) := by
  classical
  by_cases haI : a ∈ I
  · rw [memSpanSubset_iff]; exact Submodule.subset_span ⟨a, haI, rfl⟩
  · have hdepStar : ¬ IsIndepSubset uStar (insert a I) := by
      intro hind
      rw [memSpanSubset_iff] at hspan
      have hne : a ∉ I := haI
      have hspan' : uStar a ∈ Submodule.span ℝ (Set.range fun x : I => uStar x.1) := by
        simpa [Set.image_eq_range] using hspan
      obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 hspan'
      rw [isIndepSubset_iff, Fintype.linearIndependent_iff] at hind
      let f : ↥(insert a I) → ℝ := fun x =>
        if hx : x.1 ∈ I then c ⟨x.1, hx⟩ else -1
      have hzero : ∑ x : ↥(insert a I), f x • uStar x.1 = 0 := by
        let aSub : ↥(insert a I) := ⟨a, Finset.mem_insert_self a I⟩
        rw [← Finset.add_sum_erase Finset.univ (fun x : ↥(insert a I) => f x • uStar x.1)
          (Finset.mem_univ aSub)]
        have hfa : f aSub = -1 := by simp [f, aSub, hne]
        have hrest : ∑ x ∈ Finset.univ.erase aSub, f x • uStar x.1 =
            ∑ x : I, c x • uStar x.1 := by
          refine Finset.sum_bij
            (fun x hx => ⟨x.1, (Finset.mem_insert.1 x.2).resolve_left
              (fun h => (Finset.mem_erase.1 hx).1 (Subtype.ext h))⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro x₁ _ x₂ _ h
            exact Subtype.ext (Subtype.mk.inj h)
          · intro y _
            refine ⟨⟨y.1, Finset.mem_insert_of_mem y.2⟩,
              Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩, Subtype.ext rfl⟩
            intro h
            have hya : y.1 = a := congrArg Subtype.val h
            exact hne (hya ▸ y.2)
          · intro x hx
            have hxI : x.1 ∈ I := (Finset.mem_insert.1 x.2).resolve_left
              (fun h => (Finset.mem_erase.1 hx).1 (Subtype.ext h))
            simp [f, hxI]
        rw [hfa, hrest, hc, neg_one_smul, neg_add_cancel]
      have hfa0 := hind f hzero ⟨a, Finset.mem_insert_self a I⟩
      simp [f, hne] at hfa0
    have hIindepS : IsIndepSubset uS I := (hmat I hIS).2 hIindep
    have hdepS : ¬ IsIndepSubset uS (insert a I) :=
      fun h => hdepStar ((hmat (insert a I) (Finset.insert_subset haS hIS)).1 h)
    exact memSpanSubset_of_indep_of_not_indep_insert hIindepS hdepS

/-- Extract explicit real coefficients witnessing `MemSpanSubset v I x`. -/
private theorem exists_comb_of_memSpanSubset {α : Type*} {k : ℕ}
    {v : α → Fin k → ℝ} {I : Finset α} {x : Fin k → ℝ}
    (hx : MemSpanSubset v I x) :
    ∃ c : I → ℝ, x = ∑ r : I, c r • v r.1 := by
  rw [memSpanSubset_iff] at hx
  have hx' : x ∈ Submodule.span ℝ (Set.range fun r : I => v r.1) := by
    simpa [Set.image_eq_range] using hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx'
  exact ⟨c, hc.symm⟩

/-- **Piece agreement preservation via repaired `lem:linear` (`main.tex:805`)**: if `(i, j)` lies in
piece `P_{I, J}` for `(u*, w*)` with `I ×ˢ J` agreeing between `(u*, w*)` and `(uS, wS)` on `A`,
and `u', w'` satisfy the piece row and column constraints with respect to `(uS, wS)`, then
`u' ⬝ᵥ w' = A i j`. -/
private theorem inner_eq_of_piece_constraints {nR nC k : ℕ}
    {A : Matrix (Fin nR) (Fin nC) ℝ}
    {uStar uS : Fin nR → Fin k → ℝ} {wStar wS : Fin nC → Fin k → ℝ}
    {I : Finset (Fin nR)} {J : Finset (Fin nC)} {i : Fin nR} {j : Fin nC}
    {u' w' : Fin k → ℝ}
    (hCoreStar : ∀ r ∈ I, ∀ c ∈ J, dotProduct (uStar r) (wStar c) = A r c)
    (hCoreS : ∀ r ∈ I, ∀ c ∈ J, dotProduct (uS r) (wS c) = A r c)
    (hiSpanStar : MemSpanSubset uStar I (uStar i))
    (hjSpanStar : MemSpanSubset wStar J (wStar j))
    (hiEdgeStar : ∀ c ∈ J, dotProduct (uStar i) (wStar c) = A i c)
    (hjEdgeStar : ∀ r ∈ I, dotProduct (uStar r) (wStar j) = A r j)
    (hijStar : dotProduct (uStar i) (wStar j) = A i j)
    (hu'Span : MemSpanSubset uS I u')
    (hw'Span : MemSpanSubset wS J w')
    (hu'Edge : ∀ c ∈ J, dotProduct u' (wS c) = A i c)
    (hw'Edge : ∀ r ∈ I, dotProduct (uS r) w' = A r j) :
    dotProduct u' w' = A i j := by
  classical
  obtain ⟨αStar, hαStar⟩ := exists_comb_of_memSpanSubset hiSpanStar
  obtain ⟨βStar, hβStar⟩ := exists_comb_of_memSpanSubset hjSpanStar
  obtain ⟨α', hα'⟩ := exists_comb_of_memSpanSubset hu'Span
  obtain ⟨β', hβ'⟩ := exists_comb_of_memSpanSubset hw'Span
  let uLift : Fin k → ℝ := ∑ r : I, αStar r • uS r.1
  let wLift : Fin k → ℝ := ∑ c : J, βStar c • wS c.1
  let eJ : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
  let eI : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let M₁ : Matrix (Fin J.card) (Fin k) ℝ := Matrix.of fun c t => wS (eJ c).1 t
  let M₂ : Matrix (Fin I.card) (Fin k) ℝ := Matrix.of fun r t => uS (eI r).1 t
  let a : Fin J.card → ℝ := fun c => A i (eJ c).1
  let b : Fin I.card → ℝ := fun r => A (eI r).1 j
  have hM₁u' : M₁.mulVec u' = a := by
    ext c
    simpa [M₁, a, Matrix.mulVec, dotProduct_comm] using hu'Edge (eJ c).1 (eJ c).2
  have hM₁uLift : M₁.mulVec uLift = a := by
    ext c
    change dotProduct (wS (eJ c).1) uLift = A i (eJ c).1
    rw [dotProduct_comm]
    calc dotProduct uLift (wS (eJ c).1)
        = ∑ r : I, αStar r * dotProduct (uS r.1) (wS (eJ c).1) := by
          simp [uLift, sum_dotProduct, smul_dotProduct]
      _ = ∑ r : I, αStar r * dotProduct (uStar r.1) (wStar (eJ c).1) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hCoreS r.1 r.2 (eJ c).1 (eJ c).2, hCoreStar r.1 r.2 (eJ c).1 (eJ c).2]
      _ = dotProduct (uStar i) (wStar (eJ c).1) := by
          rw [hαStar]; simp [sum_dotProduct, smul_dotProduct]
      _ = A i (eJ c).1 := hiEdgeStar (eJ c).1 (eJ c).2
  have hM₂w' : M₂.mulVec w' = b := by
    ext r
    simpa [M₂, b, Matrix.mulVec] using hw'Edge (eI r).1 (eI r).2
  have hM₂wLift : M₂.mulVec wLift = b := by
    ext r
    change dotProduct (uS (eI r).1) wLift = A (eI r).1 j
    calc dotProduct (uS (eI r).1) wLift
        = ∑ c : J, βStar c * dotProduct (uS (eI r).1) (wS c.1) := by
          simp [wLift, dotProduct_sum, dotProduct_smul]
      _ = ∑ c : J, βStar c * dotProduct (uStar (eI r).1) (wStar c.1) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hCoreS (eI r).1 (eI r).2 c.1 c.2, hCoreStar (eI r).1 (eI r).2 c.1 c.2]
      _ = dotProduct (uStar (eI r).1) (wStar j) := by
          rw [hβStar]; simp [dotProduct_sum, dotProduct_smul]
      _ = A (eI r).1 j := hjEdgeStar (eI r).1 (eI r).2
  have hrowU' : ∃ x : Fin I.card → ℝ, u' = M₂ᵀ.mulVec x := by
    refine ⟨fun r => α' (eI r), ?_⟩
    ext t
    rw [hα', Finset.sum_apply, Matrix.mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.transpose_apply, M₂, Matrix.of_apply]
    rw [← Equiv.sum_comp eI (fun r : I => α' r * uS r.1 t)]
    refine Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hrowWLift : ∃ y : Fin J.card → ℝ, wLift = M₁ᵀ.mulVec y := by
    refine ⟨fun c => βStar (eJ c), ?_⟩
    ext t
    simp only [wLift, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, M₁, Matrix.of_apply]
    rw [← Equiv.sum_comp eJ (fun c : J => βStar c * wS c.1 t)]
    refine Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hlin := inner_eq_of_mulVec_eq_rowSpace M₁ M₂ hM₁u' hM₁uLift hM₂w' hM₂wLift hrowU' hrowWLift
  rw [hlin]
  calc dotProduct uLift wLift
      = ∑ r : I, αStar r * ∑ c : J, βStar c * dotProduct (uS r.1) (wS c.1) := by
        simp only [uLift, wLift, sum_dotProduct, smul_dotProduct, smul_eq_mul]
        refine Finset.sum_congr rfl fun r _ => congrArg _ ?_
        simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
    _ = ∑ r : I, αStar r * ∑ c : J, βStar c * dotProduct (uStar r.1) (wStar c.1) := by
        refine Finset.sum_congr rfl fun r _ => congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
        rw [hCoreS r.1 r.2 c.1 c.2, hCoreStar r.1 r.2 c.1 c.2]
    _ = dotProduct (uStar i) (wStar j) := by
        rw [hαStar, hβStar, sum_dotProduct]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [smul_dotProduct, smul_eq_mul]
        congr 1
        simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
    _ = A i j := hijStar

/-! ### Affine Helly's theorem and `≤ k` subfamily reduction (`main.tex:819`) -/

/-- Any finite intersection of linear subspaces of `ℝ^k` intersected with `W₀` is already cut out by
at most `finrank W₀` members of the family. -/
theorem exists_subfamily_same_inf_submodule {ι : Type*} {k : ℕ}
    (W₀ : Submodule ℝ (Fin k → ℝ)) (F : Finset ι) (W : ι → Submodule ℝ (Fin k → ℝ)) :
    ∃ F' ⊆ F, F'.card ≤ Module.finrank ℝ W₀ ∧ W₀ ⊓ F'.inf W = W₀ ⊓ F.inf W := by
  classical
  suffices h : ∀ d : ℕ, ∀ W₀ : Submodule ℝ (Fin k → ℝ), Module.finrank ℝ W₀ ≤ d →
      ∃ F' ⊆ F, F'.card ≤ Module.finrank ℝ W₀ ∧ W₀ ⊓ F'.inf W = W₀ ⊓ F.inf W from
    h (Module.finrank ℝ W₀) W₀ le_rfl
  intro d
  induction d with
  | zero =>
    intro W₀ hW₀
    have hbot : W₀ = ⊥ := Submodule.finrank_eq_zero.1 (Nat.eq_zero_of_le_zero hW₀)
    exact ⟨∅, Finset.empty_subset _, Nat.zero_le _, by simp [hbot]⟩
  | succ m ih =>
    intro W₀ hW₀
    by_cases hle : W₀ ≤ F.inf W
    · refine ⟨∅, Finset.empty_subset _, Nat.zero_le _, ?_⟩
      simp [inf_eq_left.2 hle]
    · have hex : ∃ a ∈ F, ¬ W₀ ≤ W a := by
        by_contra hall
        push Not at hall
        exact hle (Finset.le_inf hall)
      obtain ⟨a, haF, hnot⟩ := hex
      let W₁ := W₀ ⊓ W a
      have hlt : W₁ < W₀ := lt_of_le_of_ne inf_le_left fun heq => hnot (heq ▸ inf_le_right)
      have hfr : Module.finrank ℝ W₁ < Module.finrank ℝ W₀ :=
        Submodule.finrank_lt_finrank_of_lt hlt
      obtain ⟨F₁, hF₁sub, hF₁card, hF₁eq⟩ := ih W₁ (by omega)
      refine ⟨insert a F₁, Finset.insert_subset haF hF₁sub, ?_, ?_⟩
      · exact (Finset.card_insert_le a F₁).trans (by omega)
      · calc W₀ ⊓ (insert a F₁).inf W = W₀ ⊓ (W a ⊓ F₁.inf W) := by rw [Finset.inf_insert]
          _ = W₁ ⊓ F₁.inf W := by rw [inf_assoc]
          _ = W₁ ⊓ F.inf W := hF₁eq
          _ = W₀ ⊓ (W a ⊓ F.inf W) := by rw [inf_assoc]
          _ = W₀ ⊓ F.inf W := by rw [inf_eq_right.2 (Finset.inf_le haF)]

/-- **Exact `≤ k`-subfamily reduction for nonempty affine intersections**: if `S₀` and `{A a}`
are affine subspaces of `ℝ^k` with a common point, then at most `k` members of `F` cut out the
exact same intersection with `S₀`. -/
theorem exists_subfamily_same_inf_affine {ι : Type*} {k : ℕ}
    (S₀ : AffineSubspace ℝ (Fin k → ℝ)) (F : Finset ι)
    (A : ι → AffineSubspace ℝ (Fin k → ℝ))
    (hne : ∃ x₀, x₀ ∈ S₀ ∧ ∀ a ∈ F, x₀ ∈ A a) :
    ∃ F' ⊆ F, F'.card ≤ k ∧
      ∀ x, (x ∈ S₀ ∧ ∀ a ∈ F', x ∈ A a) ↔ (x ∈ S₀ ∧ ∀ a ∈ F, x ∈ A a) := by
  classical
  obtain ⟨x₀, hx₀S, hx₀F⟩ := hne
  obtain ⟨F', hF'sub, hF'card, hF'eq⟩ :=
    exists_subfamily_same_inf_submodule S₀.direction F (fun a => (A a).direction)
  have hfr : Module.finrank ℝ S₀.direction ≤ k := by
    have h1 := Submodule.finrank_le S₀.direction
    simpa [Module.finrank_pi] using h1
  refine ⟨F', hF'sub, hF'card.trans hfr, fun x => ?_⟩
  have hmem : ∀ G : Finset ι, G ⊆ F →
      ((x ∈ S₀ ∧ ∀ a ∈ G, x ∈ A a) ↔
        x -ᵥ x₀ ∈ S₀.direction ⊓ G.inf (fun a => (A a).direction)) := by
    intro G hG
    rw [Submodule.mem_inf, AffineSubspace.vsub_right_mem_direction_iff_mem hx₀S]
    have hinf : ∀ v : Fin k → ℝ,
        v ∈ G.inf (fun a => (A a).direction) ↔ ∀ a ∈ G, v ∈ (A a).direction := by
      intro v
      induction G using Finset.induction_on with
      | empty => simp
      | insert a s _ _ =>
        simp [Finset.inf_insert, Submodule.mem_inf]
    rw [hinf]
    refine and_congr Iff.rfl (forall₂_congr fun a ha => ?_)
    exact (AffineSubspace.vsub_right_mem_direction_iff_mem (hx₀F a (hG ha)) x).symm
  rw [hmem F' hF'sub, hmem F Subset.rfl, hF'eq]

/-- **Helly's theorem for affine subspaces of `ℝ^k`**: if every subfamily of size at most `k + 1`
has a common point in `S₀`, then the entire finite family has a common point in `S₀`. -/
theorem helly_affineSubspace {ι : Type*} {k : ℕ}
    (S₀ : AffineSubspace ℝ (Fin k → ℝ)) (F : Finset ι)
    (A : ι → AffineSubspace ℝ (Fin k → ℝ))
    (hlocal : ∀ F' ⊆ F, F'.card ≤ k + 1 → ∃ x, x ∈ S₀ ∧ ∀ a ∈ F', x ∈ A a) :
    ∃ x, x ∈ S₀ ∧ ∀ a ∈ F, x ∈ A a := by
  classical
  suffices h : ∀ n : ℕ, ∀ F : Finset ι, F.card = n →
      (∀ F' ⊆ F, F'.card ≤ k + 1 → ∃ x, x ∈ S₀ ∧ ∀ a ∈ F', x ∈ A a) →
      ∃ x, x ∈ S₀ ∧ ∀ a ∈ F, x ∈ A a from h F.card F rfl hlocal
  intro n
  induction n with
  | zero =>
    intro F hF hloc
    exact hloc F Subset.rfl (by omega)
  | succ m ih =>
    intro F hF hloc
    by_cases hle : F.card ≤ k + 1
    · exact hloc F Subset.rfl hle
    · have hne : F.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨a₀, ha₀⟩ := hne
      let F₁ := F.erase a₀
      have hF₁card : F₁.card = m := by rw [Finset.card_erase_of_mem ha₀, hF]; omega
      have hF₁ne : ∃ x₁, x₁ ∈ S₀ ∧ ∀ a ∈ F₁, x₁ ∈ A a :=
        ih F₁ hF₁card fun G hG hGc => hloc G (hG.trans (Finset.erase_subset _ _)) hGc
      obtain ⟨G, hGsub, hGcard, hGeq⟩ := exists_subfamily_same_inf_affine S₀ F₁ A hF₁ne
      let F' := insert a₀ G
      have hF'sub : F' ⊆ F :=
        Finset.insert_subset ha₀ (hGsub.trans (Finset.erase_subset _ _))
      have hF'card : F'.card ≤ k + 1 := (Finset.card_insert_le a₀ G).trans (by omega)
      obtain ⟨x, hxS, hxF'⟩ := hloc F' hF'sub hF'card
      have hxF₁ : ∀ a ∈ F₁, x ∈ A a :=
        ((hGeq x).1 ⟨hxS, fun a ha => hxF' a (Finset.mem_insert_of_mem ha)⟩).2
      refine ⟨x, hxS, fun a ha => ?_⟩
      by_cases h : a = a₀
      · exact h ▸ hxF' a₀ (Finset.mem_insert_self a₀ G)
      · exact hxF₁ a (Finset.mem_erase.2 ⟨h, ha⟩)

/-- **Sharpness of `k + 1` in Helly's theorem for affine subspaces** (explaining why auxiliary cores
in Proposition `P:supercore`, `main.tex:787`, must cover subsets of size `≤ k + 1` rather than
`≤ k`): in `ℝ²` (`k = 2`), three lines are pairwise consistent (`≤ 2`) yet have empty global
intersection. -/
theorem not_helly_affineSubspace_of_le_rank :
    ∃ (A : Fin 3 → AffineSubspace ℝ (Fin 2 → ℝ)),
      (∀ F' : Finset (Fin 3), F'.card ≤ 2 → ∃ x, ∀ a ∈ F', x ∈ A a) ∧
      ¬ ∃ x, ∀ a : Fin 3, x ∈ A a := by
  let L0 : AffineSubspace ℝ (Fin 2 → ℝ) :=
    { carrier := {x | x 0 = 0}
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ h1 h2 h3 => by
        simp only [Set.mem_ofPred_eq] at h1 h2 h3 ⊢
        change c * (p₁ 0 - p₂ 0) + p₃ 0 = 0
        rw [h1, h2, h3]; ring }
  let L1 : AffineSubspace ℝ (Fin 2 → ℝ) :=
    { carrier := {x | x 1 = 0}
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ h1 h2 h3 => by
        simp only [Set.mem_ofPred_eq] at h1 h2 h3 ⊢
        change c * (p₁ 1 - p₂ 1) + p₃ 1 = 0
        rw [h1, h2, h3]; ring }
  let L2 : AffineSubspace ℝ (Fin 2 → ℝ) :=
    { carrier := {x | x 0 + x 1 = 1}
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ h1 h2 h3 => by
        simp only [Set.mem_ofPred_eq] at h1 h2 h3 ⊢
        change (c * (p₁ 0 - p₂ 0) + p₃ 0) + (c * (p₁ 1 - p₂ 1) + p₃ 1) = 1
        have h : (c * (p₁ 0 - p₂ 0) + p₃ 0) + (c * (p₁ 1 - p₂ 1) + p₃ 1) =
            c * ((p₁ 0 + p₁ 1) - (p₂ 0 + p₂ 1)) + (p₃ 0 + p₃ 1) := by ring
        rw [h, h1, h2, h3]; ring }
  let A : Fin 3 → AffineSubspace ℝ (Fin 2 → ℝ) := ![L0, L1, L2]
  refine ⟨A, ?_, ?_⟩
  · intro F' hcard
    have hnotall : ¬ (0 ∈ F' ∧ 1 ∈ F' ∧ 2 ∈ F') := by
      rintro ⟨h0, h1, h2⟩
      have huniv : F' = Finset.univ := by
        ext i; fin_cases i <;> simp [h0, h1, h2]
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    by_cases h2 : (2 : Fin 3) ∉ F'
    · refine ⟨0, fun a ha => ?_⟩
      fin_cases a
      · exact rfl
      · exact rfl
      · exact (h2 ha).elim
    · push Not at h2
      by_cases h1 : (1 : Fin 3) ∉ F'
      · refine ⟨![0, 1], fun a ha => ?_⟩
        fin_cases a
        · change (![0, 1] : Fin 2 → ℝ) 0 = 0; simp
        · exact (h1 ha).elim
        · change (![0, 1] : Fin 2 → ℝ) 0 + (![0, 1] : Fin 2 → ℝ) 1 = 1; norm_num
      · push Not at h1
        have h0 : (0 : Fin 3) ∉ F' := fun h0 => hnotall ⟨h0, h1, h2⟩
        refine ⟨![1, 0], fun a ha => ?_⟩
        fin_cases a
        · exact (h0 ha).elim
        · change (![1, 0] : Fin 2 → ℝ) 1 = 0; simp
        · change (![1, 0] : Fin 2 → ℝ) 0 + (![1, 0] : Fin 2 → ℝ) 1 = 1; norm_num
  · rintro ⟨x, hx⟩
    have h0 : x 0 = 0 := hx 0
    have h1 : x 1 = 0 := hx 1
    have h2 : x 0 + x 1 = 1 := hx 2
    linarith

/-! ### Proposition `P:supercore` (`main.tex:718–849`) -/

/-- Supercore size parameter `κ₁(ε, k) = (k / ε)^{poly(k)}` (`main.tex:714, 719, 791`). -/
noncomputable def kappa1 (ε : ℝ) (k : ℕ) : ℕ :=
  kappa2 ε k + k * (((kappa2 ε k + 1) ^ k * (kappa2 ε k + 1) ^ k) + 1) ^ (k + 1)

private def rowProjAffine {nR nC k tR tC : ℕ}
    (pc : ProjectionConstraints nR nC k tR tC) (i : Fin nR) : AffineSubspace ℝ (Fin k → ℝ) where
  carrier := {x | pc.SatisfiesRow i x}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ h1 h2 h3 := by
    simp only [Set.mem_ofPred_eq, ProjectionConstraints.satisfiesRow_iff] at h1 h2 h3 ⊢
    change pc.rowProj.mulVec (c • (p₁ - p₂) + p₃) = pc.rowTarget i
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, h1, h2, h3, sub_self,
      smul_zero, zero_add]

private def colProjAffine {nR nC k tR tC : ℕ}
    (pc : ProjectionConstraints nR nC k tR tC) (j : Fin nC) : AffineSubspace ℝ (Fin k → ℝ) where
  carrier := {y | pc.SatisfiesCol j y}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ h1 h2 h3 := by
    simp only [Set.mem_ofPred_eq, ProjectionConstraints.satisfiesCol_iff] at h1 h2 h3 ⊢
    change pc.colProj.mulVec (c • (p₁ - p₂) + p₃) = pc.colTarget j
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, h1, h2, h3, sub_self,
      smul_zero, zero_add]

private def rowPieceAffine {nR nC k : ℕ} (A : Matrix (Fin nR) (Fin nC) ℝ)
    (uS : Fin nR → Fin k → ℝ) (wS : Fin nC → Fin k → ℝ) (i : Fin nR)
    (p : Finset (Fin nR) × Finset (Fin nC)) : AffineSubspace ℝ (Fin k → ℝ) where
  carrier := {x | MemSpanSubset uS p.1 x ∧ ∀ j ∈ p.2, dotProduct x (wS j) = A i j}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ h1 h2 h3 := by
    simp only [Set.mem_ofPred_eq] at h1 h2 h3 ⊢
    refine ⟨?_, ?_⟩
    · rw [memSpanSubset_iff] at h1 h2 h3 ⊢
      exact Submodule.add_mem _ (Submodule.smul_mem _ c (Submodule.sub_mem _ h1.1 h2.1)) h3.1
    · intro j hj
      change dotProduct (c • (p₁ - p₂) + p₃) (wS j) = A i j
      rw [add_dotProduct, smul_dotProduct, sub_dotProduct, h1.2 j hj, h2.2 j hj, h3.2 j hj]
      ring

private def colPieceAffine {nR nC k : ℕ} (A : Matrix (Fin nR) (Fin nC) ℝ)
    (uS : Fin nR → Fin k → ℝ) (wS : Fin nC → Fin k → ℝ) (j : Fin nC)
    (p : Finset (Fin nR) × Finset (Fin nC)) : AffineSubspace ℝ (Fin k → ℝ) where
  carrier := {y | MemSpanSubset wS p.2 y ∧ ∀ i ∈ p.1, dotProduct (uS i) y = A i j}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ h1 h2 h3 := by
    simp only [Set.mem_ofPred_eq] at h1 h2 h3 ⊢
    refine ⟨?_, ?_⟩
    · rw [memSpanSubset_iff] at h1 h2 h3 ⊢
      exact Submodule.add_mem _ (Submodule.smul_mem _ c (Submodule.sub_mem _ h1.1 h2.1)) h3.1
    · intro i hi
      change dotProduct (uS i) (c • (p₁ - p₂) + p₃) = A i j
      rw [dotProduct_add, dotProduct_smul, dotProduct_sub, h1.2 i hi, h2.2 i hi, h3.2 i hi]
      ring

/-- Extend a supercore solution `(uS, wS)` to a row vector `x ∈ αR i` satisfying all piece
constraints for `i ∈ SR` (`main.tex:819–846`, using `≤ k + 1` auxiliary cores and Affine Helly). -/
private theorem extend_row_from_supercore {nR nC k tR tC : ℕ}
    {A : Matrix (Fin nR) (Fin nC) ℝ} {pc : ProjectionConstraints nR nC k tR tC}
    {SR : Finset (Fin nR)} {SC : Finset (Fin nC)}
    {uStar : Fin nR → Fin k → ℝ} {wStar : Fin nC → Fin k → ℝ}
    (huStar : ∀ i ∈ SR, pc.SatisfiesRow i (uStar i))
    {R₀ : Finset (Fin nR)} {C₀ : Finset (Fin nC)}
    {Pieces : Finset (Finset (Fin nR) × Finset (Fin nC))}
    (hPieces : ∀ p ∈ Pieces,
      p.1 ⊆ R₀ ∧ p.2 ⊆ C₀ ∧ IsIndepSubset uStar p.1 ∧ IsIndepSubset wStar p.2 ∧
      p.1 ×ˢ p.2 ⊆ agreementGraph A SR SC uStar wStar)
    {sc : Supercore nR nC}
    (hR₀ : R₀ ⊆ sc.rows) (hC₀ : C₀ ⊆ sc.cols)
    (hEdges : ∀ r ∈ sc.rows, ∀ c ∈ sc.cols,
      (r, c) ∈ agreementGraph A SR SC uStar wStar → (r, c) ∈ sc.edges)
    (hIndR : ∀ I ⊆ sc.rows, I ∈ sc.indepR ↔ IsIndepSubset uStar I)
    (hIndC : ∀ J ⊆ sc.cols, J ∈ sc.indepC ↔ IsIndepSubset wStar J)
    (hAuxR : ∀ 𝒬 ⊆ Pieces, 𝒬.card ≤ k + 1 →
      ∃ I' ⊆ sc.rows,
        (∀ r ∈ I', r ∈ SR ∧ ∀ p ∈ 𝒬,
          IsPieceRow (agreementGraph A SR SC uStar wStar) uStar p.1 p.2 r) ∧
        ∀ i ∈ SR, (∀ p ∈ 𝒬, IsPieceRow (agreementGraph A SR SC uStar wStar) uStar p.1 p.2 i) →
          MemSpanSubset uStar I' (uStar i))
    {uS : Fin nR → Fin k → ℝ} {wS : Fin nC → Fin k → ℝ}
    (hSol : sc.IsSolution A pc uS wS)
    {αR : Fin nR → Finset (Fin k → ℝ)}
    (hαR : sc.IsValidRowAlphabet A pc uS wS αR)
    {i : Fin nR} (hiSR : i ∈ SR) :
    ∃ x ∈ αR i,
      (i ∈ sc.rows → x = uS i) ∧
      pc.SatisfiesRow i x ∧
      ∀ p ∈ Pieces, IsPieceRow (agreementGraph A SR SC uStar wStar) uStar p.1 p.2 i →
        MemSpanSubset uS p.1 x ∧ ∀ j ∈ p.2, dotProduct x (wS j) = A i j := by
  classical
  have hSol' := Supercore.isSolution_iff.1 hSol
  have hαR' := Supercore.isValidRowAlphabet_iff.1 hαR
  have hmatR : ∀ K ⊆ sc.rows, IsIndepSubset uS K ↔ IsIndepSubset uStar K := fun K hK =>
    (hSol'.2.1 K hK).trans (hIndR K hK)
  by_cases hiRS : i ∈ sc.rows
  · refine ⟨uS i, hαR'.2.1 i hiRS, fun _ => rfl, hSol'.2.2.2.1 i hiRS, ?_⟩
    intro p hp hpr
    obtain ⟨hp1sub, hp2sub, hp1ind, _, _⟩ := hPieces p hp
    obtain ⟨hspan, hadj⟩ := isPieceRow_iff.1 hpr
    refine ⟨memSpanSubset_transfer_of_same_matroid (hp1sub.trans hR₀) hiRS hmatR hp1ind hspan,
      fun j hj => ?_⟩
    exact hSol'.1 (i, j) (hEdges i hiRS j (hC₀ (hp2sub hj)) (hadj j hj))
  · let GStar := agreementGraph A SR SC uStar wStar
    let 𝒫i := Pieces.filter fun p => IsPieceRow GStar uStar p.1 p.2 i
    have hlocal : ∀ 𝒬 ⊆ 𝒫i, 𝒬.card ≤ k + 1 →
        ∃ x, x ∈ rowProjAffine pc i ∧ ∀ p ∈ 𝒬, x ∈ rowPieceAffine A uS wS i p := by
      intro 𝒬 h𝒬sub h𝒬card
      have h𝒬P : 𝒬 ⊆ Pieces := h𝒬sub.trans (Finset.filter_subset _ Pieces)
      obtain ⟨I', hI'sub, hI'mem, hI'span⟩ := hAuxR 𝒬 h𝒬P h𝒬card
      have hiAll : ∀ p ∈ 𝒬, IsPieceRow GStar uStar p.1 p.2 i :=
        fun p hp => (Finset.mem_filter.1 (h𝒬sub hp)).2
      obtain ⟨c, hc⟩ := exists_comb_of_memSpanSubset (hI'span i hiSR hiAll)
      let x : Fin k → ℝ := ∑ r : I', c r • uS r.1
      refine ⟨x, ?_, ?_⟩
      · change pc.SatisfiesRow i x
        rw [ProjectionConstraints.satisfiesRow_iff]
        calc pc.rowProj.mulVec x
            = ∑ r : I', c r • pc.rowProj.mulVec (uS r.1) := by
              simp only [x, Matrix.mulVec_sum, Matrix.mulVec_smul]
          _ = ∑ r : I', c r • pc.rowProj.mulVec (uStar r.1) := by
              refine Finset.sum_congr rfl fun r _ => congrArg (c r • ·) ?_
              have h1 := ProjectionConstraints.satisfiesRow_iff.1 (hSol'.2.2.2.1 r.1 (hI'sub r.2))
              have h2 := ProjectionConstraints.satisfiesRow_iff.1 (huStar r.1 (hI'mem r.1 r.2).1)
              exact h1.trans h2.symm
          _ = pc.rowProj.mulVec (uStar i) := by
              rw [hc, Matrix.mulVec_sum]
              refine Finset.sum_congr rfl fun r _ => (Matrix.mulVec_smul _ _ _).symm
          _ = pc.rowTarget i := ProjectionConstraints.satisfiesRow_iff.1 (huStar i hiSR)
      · intro p hp
        obtain ⟨hp1sub, hp2sub, hp1ind, _, _⟩ := hPieces p (h𝒬P hp)
        refine ⟨?_, ?_⟩
        · rw [memSpanSubset_iff]
          refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ (c r) ?_
          have hrSpan := (isPieceRow_iff.1 ((hI'mem r.1 r.2).2 p hp)).1
          exact memSpanSubset_iff.1
            (memSpanSubset_transfer_of_same_matroid (hp1sub.trans hR₀) (hI'sub r.2) hmatR
              hp1ind hrSpan)
        · intro j hj
          have hje : (i, j) ∈ GStar := (isPieceRow_iff.1 (hiAll p hp)).2 j hj
          calc dotProduct x (wS j)
              = ∑ r : I', c r * dotProduct (uS r.1) (wS j) := by
                simp [x, sum_dotProduct, smul_dotProduct]
            _ = ∑ r : I', c r * dotProduct (uStar r.1) (wStar j) := by
                refine Finset.sum_congr rfl fun r _ => congrArg (c r * ·) ?_
                have hrj : (r.1, j) ∈ GStar := (isPieceRow_iff.1 ((hI'mem r.1 r.2).2 p hp)).2 j hj
                have h1 := hSol'.1 (r.1, j) (hEdges r.1 (hI'sub r.2) j (hC₀ (hp2sub hj)) hrj)
                have h2 := (mem_agreementGraph.1 hrj).2.2
                exact h1.trans h2.symm
            _ = dotProduct (uStar i) (wStar j) := by
                rw [hc]; simp [sum_dotProduct, smul_dotProduct]
            _ = A i j := (mem_agreementGraph.1 hje).2.2
    have hglob := helly_affineSubspace (rowProjAffine pc i) 𝒫i (rowPieceAffine A uS wS i) hlocal
    obtain ⟨𝒫', h𝒫'sub, h𝒫'card, h𝒫'eq⟩ :=
      exists_subfamily_same_inf_affine (rowProjAffine pc i) 𝒫i (rowPieceAffine A uS wS i) hglob
    let ΦR : Finset (Finset (Fin nR)) := 𝒫'.image Prod.fst
    let ΦC : Finset (Finset (Fin nC)) := 𝒫'.image Prod.snd
    have hΦRsub : ΦR ⊆ sc.indepR := by
      intro I hI
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hI
      have hpP : p ∈ Pieces := (Finset.mem_filter.1 (h𝒫'sub hp)).1
      exact (hIndR p.1 ((hPieces p hpP).1.trans hR₀)).2 (hPieces p hpP).2.2.1
    have hΦCsub : ΦC ⊆ sc.indepC := by
      intro J hJ
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hJ
      have hpP : p ∈ Pieces := (Finset.mem_filter.1 (h𝒫'sub hp)).1
      exact (hIndC p.2 ((hPieces p hpP).2.1.trans hC₀)).2 (hPieces p hpP).2.2.2.1
    have hΦcard : ΦR.card + ΦC.card ≤ 2 * k := by
      have h1 : ΦR.card ≤ k := Finset.card_image_le.trans h𝒫'card
      have h2 : ΦC.card ≤ k := Finset.card_image_le.trans h𝒫'card
      omega
    have hex : ∃ x, Supercore.SatisfiesRowConstraints A pc uS wS i ΦR ΦC x := by
      obtain ⟨x₀, hx₀S, hx₀P⟩ := hglob
      refine ⟨x₀, Supercore.satisfiesRowConstraints_iff.2 ⟨hx₀S, ?_, ?_⟩⟩
      · intro I hI
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hI
        exact (hx₀P p (h𝒫'sub hp)).1
      · intro J hJ j hj
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hJ
        exact (hx₀P p (h𝒫'sub hp)).2 j hj
    obtain ⟨x, hxα, hxsat⟩ := hαR'.2.2 i ΦR hΦRsub ΦC hΦCsub hΦcard hex
    obtain ⟨hxproj, hxspan, hxedge⟩ := Supercore.satisfiesRowConstraints_iff.1 hxsat
    have hx𝒫' : x ∈ rowProjAffine pc i ∧ ∀ p ∈ 𝒫', x ∈ rowPieceAffine A uS wS i p :=
      ⟨hxproj, fun p hp => ⟨hxspan p.1 (Finset.mem_image_of_mem Prod.fst hp),
        fun j hj => hxedge p.2 (Finset.mem_image_of_mem Prod.snd hp) j hj⟩⟩
    have hxAll := (h𝒫'eq x).1 hx𝒫'
    refine ⟨x, hxα, fun h => (hiRS h).elim, hxproj, fun p hp hpr => ?_⟩
    exact hxAll.2 p (Finset.mem_filter.2 ⟨hp, hpr⟩)

/-- Symmetric column extension of a supercore solution `(uS, wS)` (`main.tex:848`). -/
private theorem extend_col_from_supercore {nR nC k tR tC : ℕ}
    {A : Matrix (Fin nR) (Fin nC) ℝ} {pc : ProjectionConstraints nR nC k tR tC}
    {SR : Finset (Fin nR)} {SC : Finset (Fin nC)}
    {uStar : Fin nR → Fin k → ℝ} {wStar : Fin nC → Fin k → ℝ}
    (hwStar : ∀ j ∈ SC, pc.SatisfiesCol j (wStar j))
    {R₀ : Finset (Fin nR)} {C₀ : Finset (Fin nC)}
    {Pieces : Finset (Finset (Fin nR) × Finset (Fin nC))}
    (hPieces : ∀ p ∈ Pieces,
      p.1 ⊆ R₀ ∧ p.2 ⊆ C₀ ∧ IsIndepSubset uStar p.1 ∧ IsIndepSubset wStar p.2 ∧
      p.1 ×ˢ p.2 ⊆ agreementGraph A SR SC uStar wStar)
    {sc : Supercore nR nC}
    (hR₀ : R₀ ⊆ sc.rows) (hC₀ : C₀ ⊆ sc.cols)
    (hEdges : ∀ r ∈ sc.rows, ∀ c ∈ sc.cols,
      (r, c) ∈ agreementGraph A SR SC uStar wStar → (r, c) ∈ sc.edges)
    (hIndR : ∀ I ⊆ sc.rows, I ∈ sc.indepR ↔ IsIndepSubset uStar I)
    (hIndC : ∀ J ⊆ sc.cols, J ∈ sc.indepC ↔ IsIndepSubset wStar J)
    (hAuxC : ∀ 𝒬 ⊆ Pieces, 𝒬.card ≤ k + 1 →
      ∃ J' ⊆ sc.cols,
        (∀ c ∈ J', c ∈ SC ∧ ∀ p ∈ 𝒬,
          IsPieceCol (agreementGraph A SR SC uStar wStar) wStar p.1 p.2 c) ∧
        ∀ j ∈ SC, (∀ p ∈ 𝒬, IsPieceCol (agreementGraph A SR SC uStar wStar) wStar p.1 p.2 j) →
          MemSpanSubset wStar J' (wStar j))
    {uS : Fin nR → Fin k → ℝ} {wS : Fin nC → Fin k → ℝ}
    (hSol : sc.IsSolution A pc uS wS)
    {αC : Fin nC → Finset (Fin k → ℝ)}
    (hαC : sc.IsValidColAlphabet A pc uS wS αC)
    {j : Fin nC} (hjSC : j ∈ SC) :
    ∃ y ∈ αC j,
      (j ∈ sc.cols → y = wS j) ∧
      pc.SatisfiesCol j y ∧
      ∀ p ∈ Pieces, IsPieceCol (agreementGraph A SR SC uStar wStar) wStar p.1 p.2 j →
        MemSpanSubset wS p.2 y ∧ ∀ i ∈ p.1, dotProduct (uS i) y = A i j := by
  classical
  have hSol' := Supercore.isSolution_iff.1 hSol
  have hαC' := Supercore.isValidColAlphabet_iff.1 hαC
  have hmatC : ∀ K ⊆ sc.cols, IsIndepSubset wS K ↔ IsIndepSubset wStar K := fun K hK =>
    (hSol'.2.2.1 K hK).trans (hIndC K hK)
  by_cases hjCS : j ∈ sc.cols
  · refine ⟨wS j, hαC'.2.1 j hjCS, fun _ => rfl, hSol'.2.2.2.2 j hjCS, ?_⟩
    intro p hp hpc
    obtain ⟨hp1sub, hp2sub, _, hp2ind, _⟩ := hPieces p hp
    obtain ⟨hspan, hadj⟩ := isPieceCol_iff.1 hpc
    refine ⟨memSpanSubset_transfer_of_same_matroid (hp2sub.trans hC₀) hjCS hmatC hp2ind hspan,
      fun i hi => ?_⟩
    exact hSol'.1 (i, j) (hEdges i (hR₀ (hp1sub hi)) j hjCS (hadj i hi))
  · let GStar := agreementGraph A SR SC uStar wStar
    let 𝒫j := Pieces.filter fun p => IsPieceCol GStar wStar p.1 p.2 j
    have hlocal : ∀ 𝒬 ⊆ 𝒫j, 𝒬.card ≤ k + 1 →
        ∃ y, y ∈ colProjAffine pc j ∧ ∀ p ∈ 𝒬, y ∈ colPieceAffine A uS wS j p := by
      intro 𝒬 h𝒬sub h𝒬card
      have h𝒬P : 𝒬 ⊆ Pieces := h𝒬sub.trans (Finset.filter_subset _ Pieces)
      obtain ⟨J', hJ'sub, hJ'mem, hJ'span⟩ := hAuxC 𝒬 h𝒬P h𝒬card
      have hjAll : ∀ p ∈ 𝒬, IsPieceCol GStar wStar p.1 p.2 j :=
        fun p hp => (Finset.mem_filter.1 (h𝒬sub hp)).2
      obtain ⟨c, hc⟩ := exists_comb_of_memSpanSubset (hJ'span j hjSC hjAll)
      let y : Fin k → ℝ := ∑ t : J', c t • wS t.1
      refine ⟨y, ?_, ?_⟩
      · change pc.SatisfiesCol j y
        rw [ProjectionConstraints.satisfiesCol_iff]
        calc pc.colProj.mulVec y
            = ∑ t : J', c t • pc.colProj.mulVec (wS t.1) := by
              simp only [y, Matrix.mulVec_sum, Matrix.mulVec_smul]
          _ = ∑ t : J', c t • pc.colProj.mulVec (wStar t.1) := by
              refine Finset.sum_congr rfl fun t _ => congrArg (c t • ·) ?_
              have h1 := ProjectionConstraints.satisfiesCol_iff.1 (hSol'.2.2.2.2 t.1 (hJ'sub t.2))
              have h2 := ProjectionConstraints.satisfiesCol_iff.1 (hwStar t.1 (hJ'mem t.1 t.2).1)
              exact h1.trans h2.symm
          _ = pc.colProj.mulVec (wStar j) := by
              rw [hc, Matrix.mulVec_sum]
              refine Finset.sum_congr rfl fun t _ => (Matrix.mulVec_smul _ _ _).symm
          _ = pc.colTarget j := ProjectionConstraints.satisfiesCol_iff.1 (hwStar j hjSC)
      · intro p hp
        obtain ⟨hp1sub, hp2sub, _, hp2ind, _⟩ := hPieces p (h𝒬P hp)
        refine ⟨?_, ?_⟩
        · rw [memSpanSubset_iff]
          refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ (c t) ?_
          have htSpan := (isPieceCol_iff.1 ((hJ'mem t.1 t.2).2 p hp)).1
          exact memSpanSubset_iff.1
            (memSpanSubset_transfer_of_same_matroid (hp2sub.trans hC₀) (hJ'sub t.2) hmatC
              hp2ind htSpan)
        · intro i hi
          have hie : (i, j) ∈ GStar := (isPieceCol_iff.1 (hjAll p hp)).2 i hi
          calc dotProduct (uS i) y
              = ∑ t : J', c t * dotProduct (uS i) (wS t.1) := by
                simp [y, dotProduct_sum, dotProduct_smul]
            _ = ∑ t : J', c t * dotProduct (uStar i) (wStar t.1) := by
                refine Finset.sum_congr rfl fun t _ => congrArg (c t * ·) ?_
                have hit : (i, t.1) ∈ GStar := (isPieceCol_iff.1 ((hJ'mem t.1 t.2).2 p hp)).2 i hi
                have h1 := hSol'.1 (i, t.1) (hEdges i (hR₀ (hp1sub hi)) t.1 (hJ'sub t.2) hit)
                have h2 := (mem_agreementGraph.1 hit).2.2
                exact h1.trans h2.symm
            _ = dotProduct (uStar i) (wStar j) := by
                rw [hc]; simp [dotProduct_sum, dotProduct_smul]
            _ = A i j := (mem_agreementGraph.1 hie).2.2
    have hglob := helly_affineSubspace (colProjAffine pc j) 𝒫j (colPieceAffine A uS wS j) hlocal
    obtain ⟨𝒫', h𝒫'sub, h𝒫'card, h𝒫'eq⟩ :=
      exists_subfamily_same_inf_affine (colProjAffine pc j) 𝒫j (colPieceAffine A uS wS j) hglob
    let ΦR : Finset (Finset (Fin nR)) := 𝒫'.image Prod.fst
    let ΦC : Finset (Finset (Fin nC)) := 𝒫'.image Prod.snd
    have hΦRsub : ΦR ⊆ sc.indepR := by
      intro I hI
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hI
      have hpP : p ∈ Pieces := (Finset.mem_filter.1 (h𝒫'sub hp)).1
      exact (hIndR p.1 ((hPieces p hpP).1.trans hR₀)).2 (hPieces p hpP).2.2.1
    have hΦCsub : ΦC ⊆ sc.indepC := by
      intro J hJ
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hJ
      have hpP : p ∈ Pieces := (Finset.mem_filter.1 (h𝒫'sub hp)).1
      exact (hIndC p.2 ((hPieces p hpP).2.1.trans hC₀)).2 (hPieces p hpP).2.2.2.1
    have hΦcard : ΦR.card + ΦC.card ≤ 2 * k := by
      have h1 : ΦR.card ≤ k := Finset.card_image_le.trans h𝒫'card
      have h2 : ΦC.card ≤ k := Finset.card_image_le.trans h𝒫'card
      omega
    have hex : ∃ y, Supercore.SatisfiesColConstraints A pc uS wS j ΦR ΦC y := by
      obtain ⟨y₀, hy₀S, hy₀P⟩ := hglob
      refine ⟨y₀, Supercore.satisfiesColConstraints_iff.2 ⟨hy₀S, ?_, ?_⟩⟩
      · intro J hJ
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hJ
        exact (hy₀P p (h𝒫'sub hp)).1
      · intro I hI i hi
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hI
        exact (hy₀P p (h𝒫'sub hp)).2 i hi
    obtain ⟨y, hyα, hysat⟩ := hαC'.2.2 j ΦR hΦRsub ΦC hΦCsub hΦcard hex
    obtain ⟨hyproj, hyspan, hyedge⟩ := Supercore.satisfiesColConstraints_iff.1 hysat
    have hy𝒫' : y ∈ colProjAffine pc j ∧ ∀ p ∈ 𝒫', y ∈ colPieceAffine A uS wS j p :=
      ⟨hyproj, fun p hp => ⟨hyspan p.2 (Finset.mem_image_of_mem Prod.snd hp),
        fun i hi => hyedge p.1 (Finset.mem_image_of_mem Prod.fst hp) i hi⟩⟩
    have hyAll := (h𝒫'eq y).1 hy𝒫'
    refine ⟨y, hyα, fun h => (hjCS h).elim, hyproj, fun p hp hpc => ?_⟩
    exact hyAll.2 p (Finset.mem_filter.2 ⟨hp, hpc⟩)

/-- **Proposition `P:supercore` (`main.tex:718–849`)**: For any `ε > 0`, `k : ℕ`, matrix `A`,
projection constraints `pc`, and submatrix `SR × SC` on which `pc` is feasible, there exists a
supercore `sc` of size at most `kappa1 ε k` (`(k / ε)^{poly(k)}`) with rank-`≤ k` matroids and a
feasible solution `(uS, wS)` such that for **every** supercore solution `(uS, wS)` and **every**
pair of valid alphabets `(αR, αC)`, there exists a near-optimal restricted factorization `(u', w')`
matching `(uS, wS)` on `(sc.rows, sc.cols)`, taking values in `(αR, αC)` on `(SR, SC)`, and
achieving `submatrixL0Error A SR SC u' w' ≤ restrictedL0Opt A pc SR SC + (ε / 2) |SR| |SC|`. -/
theorem exists_supercore_near_opt {nR nC k tR tC : ℕ} {ε : ℝ} (hε : 0 < ε)
    (A : Matrix (Fin nR) (Fin nC) ℝ) (pc : ProjectionConstraints nR nC k tR tC)
    (SR : Finset (Fin nR)) (SC : Finset (Fin nC)) (hfeas : pc.FeasibleOn SR SC) :
    ∃ sc : Supercore nR nC,
      sc.rows ⊆ SR ∧ sc.cols ⊆ SC ∧
      sc.rows.card ≤ kappa1 ε k ∧ sc.cols.card ≤ kappa1 ε k ∧
      (∀ I ∈ sc.indepR, I.card ≤ k) ∧ (∀ J ∈ sc.indepC, J.card ≤ k) ∧
      (∃ u₀ w₀, sc.IsSolution A pc u₀ w₀) ∧
      ∀ (uS : Fin nR → Fin k → ℝ) (wS : Fin nC → Fin k → ℝ),
        sc.IsSolution A pc uS wS →
        ∀ (αR : Fin nR → Finset (Fin k → ℝ)) (αC : Fin nC → Finset (Fin k → ℝ)),
          sc.IsValidRowAlphabet A pc uS wS αR →
          sc.IsValidColAlphabet A pc uS wS αC →
          ∃ (u' : Fin nR → Fin k → ℝ) (w' : Fin nC → Fin k → ℝ),
            (∀ i ∈ sc.rows, u' i = uS i) ∧
            (∀ j ∈ sc.cols, w' j = wS j) ∧
            (∀ i ∈ SR, u' i ∈ αR i) ∧
            (∀ j ∈ SC, w' j ∈ αC j) ∧
            (∀ i ∈ SR, pc.SatisfiesRow i (u' i)) ∧
            (∀ j ∈ SC, pc.SatisfiesCol j (w' j)) ∧
            (submatrixL0Error A SR SC u' w' : ℝ) ≤
              (restrictedL0Opt A pc SR SC : ℝ) + (ε / 2) * (SR.card : ℝ) * (SC.card : ℝ) := by
  classical
  obtain ⟨uStar, wStar, huStar, hwStar, hopt⟩ := exists_restrictedL0Opt_eq A pc SR SC hfeas
  let GStar := agreementGraph A SR SC uStar wStar
  have hGsub : GStar ⊆ SR ×ˢ SC := by
    intro p hp
    obtain ⟨h1, h2, _⟩ := mem_agreementGraph.1 hp
    exact Finset.mem_product.2 ⟨h1, h2⟩
  obtain ⟨R₀, C₀, hR₀sub, hC₀sub, hR₀card, hC₀card, hUncov⟩ :=
    exists_core_covering_pieces hε hGsub uStar wStar
  let IndR₀ := R₀.powerset.filter (IsIndepSubset uStar)
  let IndC₀ := C₀.powerset.filter (IsIndepSubset wStar)
  let Pieces := (IndR₀ ×ˢ IndC₀).filter fun p => p.1 ×ˢ p.2 ⊆ GStar
  have hIndR₀card : IndR₀.card ≤ (kappa2 ε k + 1) ^ k := by
    have hsub : IndR₀ ⊆ R₀.powerset.filter fun I => I.card ≤ k := by
      intro I hI
      obtain ⟨hIp, hIli⟩ := Finset.mem_filter.1 hI
      refine Finset.mem_filter.2 ⟨hIp, ?_⟩
      have := (isIndepSubset_iff.1 hIli).fintype_card_le_finrank
      simpa [Fintype.card_coe, Module.finrank_pi] using this
    calc IndR₀.card ≤ (R₀.powerset.filter fun I => I.card ≤ k).card := Finset.card_le_card hsub
      _ ≤ (R₀.card + 1) ^ k := card_powerset_le_card R₀ k
      _ ≤ (kappa2 ε k + 1) ^ k := Nat.pow_le_pow_left (Nat.add_le_add_right hR₀card 1) k
  have hIndC₀card : IndC₀.card ≤ (kappa2 ε k + 1) ^ k := by
    have hsub : IndC₀ ⊆ C₀.powerset.filter fun J => J.card ≤ k := by
      intro J hJ
      obtain ⟨hJp, hJli⟩ := Finset.mem_filter.1 hJ
      refine Finset.mem_filter.2 ⟨hJp, ?_⟩
      have := (isIndepSubset_iff.1 hJli).fintype_card_le_finrank
      simpa [Fintype.card_coe, Module.finrank_pi] using this
    calc IndC₀.card ≤ (C₀.powerset.filter fun J => J.card ≤ k).card := Finset.card_le_card hsub
      _ ≤ (C₀.card + 1) ^ k := card_powerset_le_card C₀ k
      _ ≤ (kappa2 ε k + 1) ^ k := Nat.pow_le_pow_left (Nat.add_le_add_right hC₀card 1) k
  have hPiecesCard : Pieces.card ≤ (kappa2 ε k + 1) ^ k * (kappa2 ε k + 1) ^ k := by
    calc Pieces.card ≤ (IndR₀ ×ˢ IndC₀).card := Finset.card_filter_le _ _
      _ = IndR₀.card * IndC₀.card := Finset.card_product _ _
      _ ≤ (kappa2 ε k + 1) ^ k * (kappa2 ε k + 1) ^ k := Nat.mul_le_mul hIndR₀card hIndC₀card
  let Fam := Pieces.powerset.filter fun 𝒬 => 𝒬.card ≤ k + 1
  have hFamCard : Fam.card ≤ (((kappa2 ε k + 1) ^ k * (kappa2 ε k + 1) ^ k) + 1) ^ (k + 1) := by
    calc Fam.card ≤ (Pieces.card + 1) ^ (k + 1) := card_powerset_le_card Pieces (k + 1)
      _ ≤ (((kappa2 ε k + 1) ^ k * (kappa2 ε k + 1) ^ k) + 1) ^ (k + 1) :=
          Nat.pow_le_pow_left (Nat.add_le_add_right hPiecesCard 1) (k + 1)
  let rowInt (𝒬 : Finset (Finset (Fin nR) × Finset (Fin nC))) : Finset (Fin nR) :=
    SR.filter fun i => ∀ p ∈ 𝒬, IsPieceRow GStar uStar p.1 p.2 i
  let colInt (𝒬 : Finset (Finset (Fin nR) × Finset (Fin nC))) : Finset (Fin nC) :=
    SC.filter fun j => ∀ p ∈ 𝒬, IsPieceCol GStar wStar p.1 p.2 j
  let auxR (𝒬 : Finset (Finset (Fin nR) × Finset (Fin nC))) : Finset (Fin nR) :=
    Classical.choose (exists_indep_subset_same_span uStar (rowInt 𝒬))
  have hauxR (𝒬 : Finset (Finset (Fin nR) × Finset (Fin nC))) :=
    Classical.choose_spec (exists_indep_subset_same_span uStar (rowInt 𝒬))
  let auxC (𝒬 : Finset (Finset (Fin nR) × Finset (Fin nC))) : Finset (Fin nC) :=
    Classical.choose (exists_indep_subset_same_span wStar (colInt 𝒬))
  have hauxC (𝒬 : Finset (Finset (Fin nR) × Finset (Fin nC))) :=
    Classical.choose_spec (exists_indep_subset_same_span wStar (colInt 𝒬))
  let RS : Finset (Fin nR) := R₀ ∪ Fam.biUnion auxR
  let CS : Finset (Fin nC) := C₀ ∪ Fam.biUnion auxC
  let sc : Supercore nR nC :=
    { rows := RS
      cols := CS
      edges := GStar.filter fun p => p.1 ∈ RS ∧ p.2 ∈ CS
      indepR := RS.powerset.filter (IsIndepSubset uStar)
      indepC := CS.powerset.filter (IsIndepSubset wStar)
      edges_subset := fun p hp => Finset.mem_product.2 (Finset.mem_filter.1 hp).2
      indepR_subset := fun _ hI => Finset.mem_powerset.1 (Finset.mem_filter.1 hI).1
      indepC_subset := fun _ hJ => Finset.mem_powerset.1 (Finset.mem_filter.1 hJ).1 }
  have hRSsub : RS ⊆ SR := by
    intro i hi
    rcases Finset.mem_union.1 hi with hi₀ | hiA
    · exact hR₀sub hi₀
    · obtain ⟨𝒬, _, hi𝒬⟩ := Finset.mem_biUnion.1 hiA
      exact (Finset.mem_filter.1 ((hauxR 𝒬).1 hi𝒬)).1
  have hCSsub : CS ⊆ SC := by
    intro j hj
    rcases Finset.mem_union.1 hj with hj₀ | hjA
    · exact hC₀sub hj₀
    · obtain ⟨𝒬, _, hj𝒬⟩ := Finset.mem_biUnion.1 hjA
      exact (Finset.mem_filter.1 ((hauxC 𝒬).1 hj𝒬)).1
  have hRScard : RS.card ≤ kappa1 ε k := by
    calc RS.card ≤ R₀.card + (Fam.biUnion auxR).card := Finset.card_union_le _ _
      _ ≤ kappa2 ε k + ∑ 𝒬 ∈ Fam, (auxR 𝒬).card := Nat.add_le_add hR₀card Finset.card_biUnion_le
      _ ≤ kappa2 ε k + ∑ _𝒬 ∈ Fam, k :=
          Nat.add_le_add_left (Finset.sum_le_sum fun 𝒬 _ => (hauxR 𝒬).2.2.1) _
      _ = kappa2 ε k + k * Fam.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ kappa1 ε k := Nat.add_le_add_left (Nat.mul_le_mul_left k hFamCard) _
  have hCScard : CS.card ≤ kappa1 ε k := by
    calc CS.card ≤ C₀.card + (Fam.biUnion auxC).card := Finset.card_union_le _ _
      _ ≤ kappa2 ε k + ∑ 𝒬 ∈ Fam, (auxC 𝒬).card := Nat.add_le_add hC₀card Finset.card_biUnion_le
      _ ≤ kappa2 ε k + ∑ _𝒬 ∈ Fam, k :=
          Nat.add_le_add_left (Finset.sum_le_sum fun 𝒬 _ => (hauxC 𝒬).2.2.1) _
      _ = kappa2 ε k + k * Fam.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ kappa1 ε k := Nat.add_le_add_left (Nat.mul_le_mul_left k hFamCard) _
  have hPiecesProp : ∀ p ∈ Pieces,
      p.1 ⊆ R₀ ∧ p.2 ⊆ C₀ ∧ IsIndepSubset uStar p.1 ∧ IsIndepSubset wStar p.2 ∧
      p.1 ×ˢ p.2 ⊆ GStar := by
    intro p hp
    obtain ⟨hp12, hpG⟩ := Finset.mem_filter.1 hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp12
    obtain ⟨h1sub, h1ind⟩ := Finset.mem_filter.1 hp1
    obtain ⟨h2sub, h2ind⟩ := Finset.mem_filter.1 hp2
    exact ⟨Finset.mem_powerset.1 h1sub, Finset.mem_powerset.1 h2sub, h1ind, h2ind, hpG⟩
  refine ⟨sc, hRSsub, hCSsub, hRScard, hCScard, ?_, ?_, ?_, ?_⟩
  · intro I hI
    have hli := (Finset.mem_filter.1 hI).2
    have := (isIndepSubset_iff.1 hli).fintype_card_le_finrank
    simpa [Fintype.card_coe, Module.finrank_pi] using this
  · intro J hJ
    have hli := (Finset.mem_filter.1 hJ).2
    have := (isIndepSubset_iff.1 hli).fintype_card_le_finrank
    simpa [Fintype.card_coe, Module.finrank_pi] using this
  · refine ⟨uStar, wStar, Supercore.isSolution_iff.2 ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · intro p hp; exact (mem_agreementGraph.1 (Finset.mem_filter.1 hp).1).2.2
    · intro I hI; simp [sc, hI]
    · intro J hJ; simp [sc, hJ]
    · intro i hi; exact huStar i (hRSsub hi)
    · intro j hj; exact hwStar j (hCSsub hj)
  · intro uS wS hSol αR αC hαR hαC
    have hRowExt : ∀ i ∈ SR, ∃ x ∈ αR i, (i ∈ sc.rows → x = uS i) ∧ pc.SatisfiesRow i x ∧
        ∀ p ∈ Pieces, IsPieceRow GStar uStar p.1 p.2 i →
          MemSpanSubset uS p.1 x ∧ ∀ j ∈ p.2, dotProduct x (wS j) = A i j := fun i hi =>
      extend_row_from_supercore huStar hPiecesProp Finset.subset_union_left
        Finset.subset_union_left
        (fun r hr c hc hrc => Finset.mem_filter.2 ⟨hrc, hr, hc⟩)
        (fun I hI => by simp [sc, hI]) (fun J hJ => by simp [sc, hJ])
        (fun 𝒬 h𝒬P h𝒬c => by
          have h𝒬Fam : 𝒬 ∈ Fam := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 h𝒬P, h𝒬c⟩
          refine ⟨auxR 𝒬,
            (Finset.subset_biUnion_of_mem auxR h𝒬Fam).trans Finset.subset_union_right,
            fun r hr => Finset.mem_filter.1 ((hauxR 𝒬).1 hr),
            fun i' hi' hpr => ?_⟩
          rw [memSpanSubset_iff, (hauxR 𝒬).2.2.2]
          exact Submodule.subset_span ⟨i', Finset.mem_filter.2 ⟨hi', hpr⟩, rfl⟩)
        hSol hαR hi
    have hColExt : ∀ j ∈ SC, ∃ y ∈ αC j, (j ∈ sc.cols → y = wS j) ∧ pc.SatisfiesCol j y ∧
        ∀ p ∈ Pieces, IsPieceCol GStar wStar p.1 p.2 j →
          MemSpanSubset wS p.2 y ∧ ∀ i ∈ p.1, dotProduct (uS i) y = A i j := fun j hj =>
      extend_col_from_supercore hwStar hPiecesProp Finset.subset_union_left
        Finset.subset_union_left
        (fun r hr c hc hrc => Finset.mem_filter.2 ⟨hrc, hr, hc⟩)
        (fun I hI => by simp [sc, hI]) (fun J hJ => by simp [sc, hJ])
        (fun 𝒬 h𝒬P h𝒬c => by
          have h𝒬Fam : 𝒬 ∈ Fam := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 h𝒬P, h𝒬c⟩
          refine ⟨auxC 𝒬,
            (Finset.subset_biUnion_of_mem auxC h𝒬Fam).trans Finset.subset_union_right,
            fun c hc => Finset.mem_filter.1 ((hauxC 𝒬).1 hc),
            fun j' hj' hpc => ?_⟩
          rw [memSpanSubset_iff, (hauxC 𝒬).2.2.2]
          exact Submodule.subset_span ⟨j', Finset.mem_filter.2 ⟨hj', hpc⟩, rfl⟩)
        hSol hαC hj
    let u' : Fin nR → Fin k → ℝ := fun i =>
      if hi : i ∈ SR then Classical.choose (hRowExt i hi) else 0
    let w' : Fin nC → Fin k → ℝ := fun j =>
      if hj : j ∈ SC then Classical.choose (hColExt j hj) else 0
    have hu'Spec (i : Fin nR) (hi : i ∈ SR) := Classical.choose_spec (hRowExt i hi)
    have hw'Spec (j : Fin nC) (hj : j ∈ SC) := Classical.choose_spec (hColExt j hj)
    refine ⟨u', w', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [u', hRSsub hi, ↓reduceDIte]
      exact (hu'Spec i (hRSsub hi)).2.1 hi
    · intro j hj
      simp only [w', hCSsub hj, ↓reduceDIte]
      exact (hw'Spec j (hCSsub hj)).2.1 hj
    · intro i hi; simp only [u', hi, ↓reduceDIte]; exact (hu'Spec i hi).1
    · intro j hj; simp only [w', hj, ↓reduceDIte]; exact (hw'Spec j hj).1
    · intro i hi; simp only [u', hi, ↓reduceDIte]; exact (hu'Spec i hi).2.2.1
    · intro j hj; simp only [w', hj, ↓reduceDIte]; exact (hw'Spec j hj).2.2.1
    · -- Every edge covered by a piece in `(R₀, C₀)` is preserved by `(u', w')`.
      let Gcov := GStar.filter fun e => ∃ I ⊆ R₀, ∃ J ⊆ C₀, EdgeInPiece GStar uStar wStar I J e
      let Guncov := GStar.filter fun e => ¬ ∃ I ⊆ R₀, ∃ J ⊆ C₀, EdgeInPiece GStar uStar wStar I J e
      have hGcovSub : Gcov ⊆ agreementGraph A SR SC u' w' := by
        intro ⟨i, j⟩ hij
        obtain ⟨hijG, I, hIsub, J, hJsub, hP⟩ := Finset.mem_filter.1 hij
        obtain ⟨hIind, hJind, hIJG, hPR, hPC, _⟩ := edgeInPiece_iff.1 hP
        obtain ⟨hiSR, hjSC, hijEq⟩ := mem_agreementGraph.1 hijG
        have hpMem : (I, J) ∈ Pieces := Finset.mem_filter.2
          ⟨Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hIsub, hIind⟩,
            Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hJsub, hJind⟩⟩, hIJG⟩
        have hu'P := (hu'Spec i hiSR).2.2.2 (I, J) hpMem hPR
        have hw'P := (hw'Spec j hjSC).2.2.2 (I, J) hpMem hPC
        have hSol' := Supercore.isSolution_iff.1 hSol
        refine mem_agreementGraph.2 ⟨hiSR, hjSC, ?_⟩
        simp only [u', w', hiSR, hjSC, ↓reduceDIte]
        exact inner_eq_of_piece_constraints
          (fun r hr c hc => by
            have hrc : (r, c) ∈ I ×ˢ J := Finset.mem_product.2 ⟨hr, hc⟩
            exact (mem_agreementGraph.1 (hIJG hrc)).2.2)
          (fun r hr c hc => by
            have hrc : (r, c) ∈ I ×ˢ J := Finset.mem_product.2 ⟨hr, hc⟩
            exact hSol'.1 (r, c) (Finset.mem_filter.2
              ⟨hIJG hrc, Finset.subset_union_left (hIsub hr), Finset.subset_union_left (hJsub hc)⟩))
          (isPieceRow_iff.1 hPR).1 (isPieceCol_iff.1 hPC).1
          (fun c hc => (mem_agreementGraph.1 ((isPieceRow_iff.1 hPR).2 c hc)).2.2)
          (fun r hr => (mem_agreementGraph.1 ((isPieceCol_iff.1 hPC).2 r hr)).2.2)
          hijEq hu'P.1 hw'P.1 hu'P.2 hw'P.2
      have hcardPart := Finset.card_filter_add_card_filter_not (s := GStar)
        (p := fun e => ∃ I ⊆ R₀, ∃ J ⊆ C₀, EdgeInPiece GStar uStar wStar I J e)
      have hcompStar := card_agreementGraph_add_submatrixL0Error A SR SC uStar wStar
      have hcompNew := card_agreementGraph_add_submatrixL0Error A SR SC u' w'
      have hcovLe : Gcov.card ≤ (agreementGraph A SR SC u' w').card :=
        Finset.card_le_card hGcovSub
      have huncovEq : ({e ∈ GStar | ¬ ∃ I ⊆ R₀, ∃ J ⊆ C₀,
          EdgeInPiece GStar uStar wStar I J e} : Set (Fin nR × Fin nC)).ncard = Guncov.card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext e; simp [Guncov]
      rw [huncovEq] at hUncov
      have hErrLe : (submatrixL0Error A SR SC u' w' : ℝ) ≤
          (submatrixL0Error A SR SC uStar wStar : ℝ) + (Guncov.card : ℝ) := by
        have hnat : submatrixL0Error A SR SC u' w' ≤
            submatrixL0Error A SR SC uStar wStar + Guncov.card := by
          have hcp : Gcov.card + Guncov.card = (agreementGraph A SR SC uStar wStar).card :=
            hcardPart
          omega
        exact_mod_cast hnat
      rw [hopt] at hErrLe
      linarith

end Papers.arxiv_2311_00892
