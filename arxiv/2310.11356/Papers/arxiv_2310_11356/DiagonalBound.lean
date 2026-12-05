module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "The interplay between
   bounded ranks of tensors arising from partitions", arXiv:2310.11356,
   https://arxiv.org/abs/2310.11356v1, DOI: https://doi.org/10.1112/mtk.12277. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11356.Defs
public import Papers.arxiv_2310_11356.DualAndNaslund
public import Papers.arxiv_2310_11356.RankBasics
public import Papers.arxiv_2310_11356.Fragmentation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power Lower Bound on Ranks of Products of Diagonal Tensors

This module formalizes Section 3, Theorem 1.4, and Corollary 1.6 of Thomas Karam's
*The interplay between bounded ranks of tensors arising from partitions* (`arXiv:2310.11356`),
under standard Lean axioms:

1. **Section 3.1 examples**: linear lower bounds when a part of `P` is not contained in any part
   of any partition in `R` (`example3_not_contained_part_lower_bound`,
   `example2_single_partition_lower_bound`), common-part rank reduction
   (`example4_common_part_reduction`), and the strict lower bound `2 ≤ rRank R (deltaPart F P)`
   whenever `2 ≤ |α|` (`two_le_rRank_deltaPart_of_not_le`).
2. **Theorem 1.4 (Diagonal bound theorem)**: for any `|s| ≥ 2`, any partition `P` of `s`, and any
   nonempty partition family `R` such that `P` refines no partition in `R`, we have
   `|α| ^ c(|s|) ≤ rRank R (deltaPart F P)` with `c(d) = 3^(-2^(d+1))`
   (`diagonal_bound_subset`, `diagonal_bound_theorem`).
3. **Corollary 1.6**: if `R₂` does not refine `R₁`, there exists a tensor `T` of `R₂`-rank `1`
   and `R₁`-rank at least `n ^ c(d)` (`diagonal_bound_corollary`).
-/

namespace Papers.arxiv_2310_11356

public section

section ExamplesSection3

private theorem slice_sum {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    {F : Type*} [AddCommMonoid F] {s J : Finset ι} (hJ : J ⊆ s)
    {κ : Type*} (u : Finset κ) (f : κ → Tensor X F s) (y : ∀ j : ↥(s \ J), X j) :
    slice hJ (∑ i ∈ u, f i) y = ∑ i ∈ u, slice hJ (f i) y := by
  funext z
  simp [slice_apply, Finset.sum_apply]

private theorem deltaPart_const_eq_one {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (P : Finpartition s) {F : Type*} [CommMonoidWithZero F] {α : Type*} [DecidableEq α]
    (a₀ : α) :
    deltaPart F (α := α) P (fun _ => a₀) = 1 := by
  rw [deltaPart_apply]
  refine Finset.prod_eq_one fun J _ => ?_
  simp [deltaSet_apply, restrict_apply]

private theorem slice_deltaPart_const {ι : Type*} [DecidableEq ι] {s J₀ : Finset ι}
    {P : Finpartition s} (hJ₀ : J₀ ∈ P.parts)
    {F : Type*} [CommMonoidWithZero F] {α : Type*} [DecidableEq α] (a₀ : α) :
    slice (P.subset hJ₀) (deltaPart F (α := α) P) (fun _ => a₀) =
      deltaId F (α := α) J₀ := by
  funext z
  rw [slice_apply, deltaPart_eq_mulSplit hJ₀, mulSplit_glue, deltaPart_const_eq_one, one_mul]
  rw [deltaSet_apply, deltaId_apply]

/-- Example 3.3: if `P` has a part `J₀` that is not contained in any part of any partition in
the nonempty family `R`, then the `R`-rank of `Δ_P` is at least `|α|`. -/
theorem example3_not_contained_part_lower_bound
    {ι : Type*} [DecidableEq ι] {s : Finset ι} {P : Finpartition s}
    {R : Finset (Finpartition s)} (hR : R.Nonempty)
    {J₀ : Finset ι} (hJ₀ : J₀ ∈ P.parts)
    (hNotSub : ∀ Q ∈ R, ∀ J ∈ Q.parts, ¬(J₀ ⊆ J))
    {F : Type*} [Field F] {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] :
    Fintype.card α ≤ rRank R (deltaPart F (α := α) P) := by
  have hJ₀ne : J₀.Nonempty := P.nonempty_of_mem_parts hJ₀
  have hJ₀sub : J₀ ⊆ s := P.subset hJ₀
  have hsne : s.Nonempty := hJ₀ne.mono hJ₀sub
  have hJ₀2 : 2 ≤ J₀.card := by
    by_contra hlt
    have hcard1 : J₀.card = 1 := by
      have := hJ₀ne.card_pos
      omega
    rcases Finset.card_eq_one.mp hcard1 with ⟨j, rfl⟩
    rcases hR with ⟨Q, hQ⟩
    rcases Q.exists_mem (hJ₀sub (Finset.mem_singleton_self j)) with ⟨K, hK, hjK⟩
    exact hNotSub Q hQ K hK (Finset.singleton_subset_iff.mpr hjK)
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let y : ∀ _ : ↥(s \ J₀), α := fun _ => a₀
  have hdecomp := hasRRankLe_rRank hsne hR (deltaPart F (α := α) P)
  rcases (hasRRankLe_def _ _ _).mp hdecomp with ⟨f, hf, hsum⟩
  have hslice_le :
      HasRRankLe (R_pr J₀) (rRank R (deltaPart F (α := α) P)) (deltaId F (α := α) J₀) := by
    rw [hasRRankLe_def]
    refine ⟨fun i => slice hJ₀sub (f i) y, fun i => ?_, ?_⟩
    · rcases (hasRRankOne_def _ _).mp (hf i) with ⟨Q, hQR, hQf⟩
      exact slice_hasRRankOne_R_pr_of_not_contained hJ₀sub hJ₀ne (hNotSub Q hQR) hQf y
    · calc
        deltaId F (α := α) J₀ = slice hJ₀sub (deltaPart F (α := α) P) y :=
          (slice_deltaPart_const hJ₀ a₀).symm
        _ = slice hJ₀sub (∑ i, f i) y := congrArg (fun S => slice hJ₀sub S y) hsum
        _ = ∑ i, slice hJ₀sub (f i) y := slice_sum hJ₀sub Finset.univ f y
  exact hasRRankLe_R_pr_deltaId_ge hJ₀2 hslice_le

/-- Example 3.2: if `P` is not finer than `Q`, then the `{Q}`-rank of `Δ_P` is at least `|α|`. -/
theorem example2_single_partition_lower_bound
    {ι : Type*} [DecidableEq ι] {s : Finset ι} {P Q : Finpartition s}
    (hNotLe : ¬(P ≤ Q))
    {F : Type*} [Field F] {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] :
    Fintype.card α ≤ rRank ({Q} : Finset (Finpartition s)) (deltaPart F (α := α) P) := by
  have hex : ∃ J₀ ∈ P.parts, ∀ K ∈ Q.parts, ¬(J₀ ⊆ K) := by
    by_contra hall
    push Not at hall
    exact hNotLe fun J hJ => hall J hJ
  rcases hex with ⟨J₀, hJ₀, hNotSub⟩
  refine example3_not_contained_part_lower_bound (Finset.singleton_nonempty Q) hJ₀ ?_
  intro Q' hQ'
  rw [Finset.mem_singleton.mp hQ']
  exact hNotSub

/-- Example 3.4: if a proper part `J₀` belongs to `P` and to every partition in `R`, then
specializing coordinates in `J₀` to a constant reduces `R`-rank of `Δ_P` to the
`R_comp R J₀`-rank of `Δ_{P \ {J₀}}`. -/
theorem example4_common_part_reduction
    {ι : Type*} [DecidableEq ι] {s J₀ : Finset ι} {P : Finpartition s}
    (hJ₀ : J₀ ∈ P.parts) (hJ₀ne : J₀ ≠ s)
    {R : Finset (Finpartition s)} (hR : R.Nonempty)
    (hCommon : ∀ Q ∈ R, J₀ ∈ Q.parts)
    {F : Type*} [CommSemiring F] {α : Type*} [Finite α] [Nonempty α] [DecidableEq α] :
    rRank (R_comp R J₀) (deltaPart F (α := α) (P.avoid J₀)) ≤
      rRank R (deltaPart F (α := α) P) := by
  have hJ₀sub : J₀ ⊆ s := P.subset hJ₀
  have hsne : s.Nonempty := (P.nonempty_of_mem_parts hJ₀).mono hJ₀sub
  have hsdiff_ne : (s \ J₀).Nonempty :=
    Finset.sdiff_nonempty.mpr fun h => hJ₀ne (hJ₀sub.antisymm h)
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let z₀ : ∀ _ : J₀, α := fun _ => a₀
  let spec : Tensor (fun _ => α) F s → Tensor (fun _ => α) F (s \ J₀) :=
    fun T y => T (glue (X := fun _ => α) hJ₀sub y z₀)
  have hspec_delta : spec (deltaPart F (α := α) P) = deltaPart F (α := α) (P.avoid J₀) := by
    funext y
    change deltaPart F (α := α) P (glue (X := fun _ => α) hJ₀sub y z₀) = _
    rw [deltaPart_eq_mulSplit hJ₀, mulSplit_glue, deltaSet_apply]
    rw [ite_eq_left_iff.mpr fun h => absurd (fun _ _ => rfl) h, mul_one]
  have hdecomp := hasRRankLe_rRank hsne hR (deltaPart F (α := α) P)
  rcases (hasRRankLe_def _ _ _).mp hdecomp with ⟨f, hf, hsum⟩
  refine rRank_le_of_hasRRankLe ?_
  rw [hasRRankLe_def]
  refine ⟨fun i => spec (f i), fun i => ?_, ?_⟩
  · rcases (hasRRankOne_def _ _).mp (hf i) with ⟨Q, hQR, hQf⟩
    have hJQ : J₀ ∈ Q.parts := hCommon Q hQR
    rcases (hasPartRankOne_def _ _).mp hQf with ⟨a, ha⟩
    have hav : (Q.avoid J₀).parts = Q.parts.erase J₀ := parts_avoid_of_mem hJQ
    have hKmem : ∀ K : (Q.avoid J₀).parts, K.1 ∈ Q.parts := fun K =>
      (Finset.mem_erase.mp (by rw [← hav]; exact K.2)).2
    let a' : ∀ K : (Q.avoid J₀).parts, Tensor (fun _ => α) F K.1 := fun K => a ⟨K.1, hKmem K⟩
    let A : Tensor (fun _ => α) F (s \ J₀) :=
      fun y =>
        ∏ K : (Q.avoid J₀).parts, a' K (restrict (X := fun _ => α) ((Q.avoid J₀).subset K.2) y)
    have hA : HasPartRankOne (Q.avoid J₀) A :=
      (hasPartRankOne_def _ _).mpr ⟨a', fun _ => rfl⟩
    have hspec_eq : spec (f i) = a ⟨J₀, hJQ⟩ z₀ • A := by
      funext y
      change f i (glue (X := fun _ => α) hJ₀sub y z₀) = a ⟨J₀, hJQ⟩ z₀ * A y
      rw [ha (glue (X := fun _ => α) hJ₀sub y z₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨J₀, hJQ⟩ : Q.parts))]
      congr 1
      · congr 1
        funext j
        simp [restrict_apply, glue_apply_mem, j.2]
      · refine Finset.prod_bij
          (fun K hK => (⟨K.1, hav ▸ Finset.mem_erase.mpr
            ⟨fun h => (Finset.mem_erase.mp hK).1 (Subtype.ext h), K.2⟩⟩ : (Q.avoid J₀).parts))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : (Q.avoid J₀).parts → Finset ι) h))
          ?_ ?_
        · intro K _
          have hK' : K.1 ∈ Q.parts.erase J₀ := hav ▸ K.2
          refine ⟨⟨K.1, (Finset.mem_erase.mp hK').2⟩, ?_, Subtype.ext rfl⟩
          exact Finset.mem_erase.mpr
            ⟨fun h => (Finset.mem_erase.mp hK').1 (congrArg Subtype.val h), Finset.mem_univ _⟩
        · intro K hK
          congr 1
          funext j
          have hnotJ₀ : j.1 ∉ J₀ := by
            have hKne : K.1 ≠ J₀ := fun h => (Finset.mem_erase.mp hK).1 (Subtype.ext h)
            exact Finset.disjoint_left.mp (Q.disjoint K.2 hJQ hKne) j.2
          simp [restrict_apply, glue_apply_notMem, hnotJ₀]
    rw [hasRRankOne_def]
    refine ⟨Q.avoid J₀, mem_R_comp.mpr ⟨Q, hQR, hJQ, rfl⟩, ?_⟩
    dsimp only
    rw [hspec_eq]
    exact hasPartRankOne_smul hsdiff_ne (a ⟨J₀, hJQ⟩ z₀) hA
  · funext y
    rw [← hspec_delta, Finset.sum_apply]
    change deltaPart F (α := α) P (glue (X := fun _ => α) hJ₀sub y z₀) =
      ∑ i, f i (glue (X := fun _ => α) hJ₀sub y z₀)
    exact (congrFun hsum (glue (X := fun _ => α) hJ₀sub y z₀)).trans
      (Finset.sum_apply (glue (X := fun _ => α) hJ₀sub y z₀) Finset.univ f)

/-- Whenever `|α| ≥ 2` and `P` is not finer than any partition in the nonempty family `R`, the
`R`-rank of `Δ_P` is at least `2`. -/
theorem two_le_rRank_deltaPart_of_not_le
    {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {P : Finpartition s} {R : Finset (Finpartition s)} (hR : R.Nonempty)
    (hNotLe : ∀ Q ∈ R, ¬(P ≤ Q))
    {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 2 ≤ Fintype.card α) :
    2 ≤ rRank R (deltaPart F (α := α) P) := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hsne : s.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rcases hR with ⟨Q, hQ⟩
    apply hNotLe Q hQ
    intro J hJ
    exfalso
    rcases P.nonempty_of_mem_parts hJ with ⟨x, hx⟩
    have : x ∈ (∅ : Finset ι) := hempty ▸ P.subset hJ hx
    exact Finset.notMem_empty x this
  set k := rRank R (deltaPart F (α := α) P)
  have hk0 : k ≠ 0 := by
    intro h0
    exact deltaPart_ne_zero P ((rRank_eq_zero_iff hsne hR _).mp h0)
  have hk1 : k ≠ 1 := by
    intro h1
    have hdecomp := hasRRankLe_rRank hsne hR (deltaPart F (α := α) P)
    rw [show rRank R (deltaPart F (α := α) P) = 1 from h1, hasRRankLe_def] at hdecomp
    rcases hdecomp with ⟨f, hf, hsum⟩
    have hf0 : deltaPart F (α := α) P = f 0 := by
      simpa using hsum
    have hone : HasRRankOne R (deltaPart F (α := α) P) := hf0 ▸ hf 0
    rcases (hasRRankOne_def _ _).mp hone with ⟨Q, hQR, hQP⟩
    have hle1 : rRank ({Q} : Finset (Finpartition s)) (deltaPart F (α := α) P) ≤ 1 :=
      rRank_le_one_of_hasRRankOne
        ((hasRRankOne_def _ _).mpr ⟨Q, Finset.mem_singleton_self Q, hQP⟩)
    have hge : Fintype.card α ≤ rRank ({Q} : Finset (Finpartition s)) (deltaPart F (α := α) P) :=
      example2_single_partition_lower_bound (hNotLe Q hQR)
    omega
  omega

end ExamplesSection3

section DiagonalBoundHelpers

/-- Sequence `a(m) = (3^m - 1) / 2` tracking the factor of `3` accumulated across fragmentation
steps. -/
private def threePowHalf : ℕ → ℕ
  | 0 => 0
  | m + 1 => 3 * threePowHalf m + 1

private theorem two_mul_threePowHalf_add_one (m : ℕ) :
    2 * threePowHalf m + 1 = 3 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [threePowHalf, pow_succ]
    omega

private theorem threePowHalf_add_pow (m : ℕ) :
    threePowHalf m + 3 ^ m = threePowHalf (m + 1) := by
  have h := two_mul_threePowHalf_add_one m
  simp only [threePowHalf]
  omega

private theorem threePowHalf_mono {a b : ℕ} (h : a ≤ b) :
    threePowHalf a ≤ threePowHalf b := by
  have ha := two_mul_threePowHalf_add_one a
  have hb := two_mul_threePowHalf_add_one b
  have hp : 3 ^ a ≤ 3 ^ b := Nat.pow_le_pow_right (by omega) h
  omega

private theorem cExp_le_half (d : ℕ) : cExp d ≤ 1 / 2 := by
  rw [cExp_def]
  have hpow : (1 : ℕ) ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
  have hle : (-(2 ^ (d + 1) : ℤ)) ≤ -1 := by
    have : (1 : ℤ) ≤ (2 ^ (d + 1) : ℤ) := by exact_mod_cast hpow
    linarith
  calc
    (3 : ℝ) ^ (-(2 ^ (d + 1) : ℤ)) ≤ (3 : ℝ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hle
    _ = 1 / 3 := by norm_num
    _ ≤ 1 / 2 := by norm_num

private theorem cExp_le_one (d : ℕ) : cExp d ≤ 1 :=
  (cExp_le_half d).trans (by norm_num)

private theorem cExp_antitone {a b : ℕ} (h : a ≤ b) : cExp b ≤ cExp a := by
  rw [cExp_def, cExp_def]
  have hpow : (2 ^ (a + 1) : ℕ) ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hle : (-(2 ^ (b + 1) : ℤ)) ≤ -(2 ^ (a + 1) : ℤ) := by
    have : (2 ^ (a + 1) : ℤ) ≤ (2 ^ (b + 1) : ℤ) := by exact_mod_cast hpow
    linarith
  exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hle

private theorem parts_top_eq_singleton {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (hs : s.Nonempty) : (⊤ : Finpartition s).parts = {s} := by
  apply Finset.Subset.antisymm (Finpartition.parts_top_subset s)
  rcases (⊤ : Finpartition s).parts_nonempty hs.ne_empty with ⟨J, hJ⟩
  have hJs : J = s := Finset.mem_singleton.mp (Finpartition.parts_top_subset s hJ)
  exact Finset.singleton_subset_iff.mpr (hJs ▸ hJ)

private theorem eq_top_of_mem_parts {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {P : Finpartition s} (hs : s ∈ P.parts) : P = ⊤ := by
  have hsne : s.Nonempty := P.nonempty_of_mem_parts hs
  apply Finpartition.ext
  rw [parts_top_eq_singleton hsne]
  ext K
  rw [Finset.mem_singleton]
  constructor
  · intro hK
    by_contra hKne
    have hdisj : Disjoint K s := P.disjoint hK hs hKne
    rcases P.nonempty_of_mem_parts hK with ⟨x, hx⟩
    exact Finset.disjoint_left.mp hdisj hx (P.subset hK hx)
  · rintro rfl
    exact hs

private theorem deltaPart_top_eq_deltaId {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (hs : s.Nonempty) {F : Type*} [CommMonoidWithZero F] {α : Type*} [DecidableEq α] :
    deltaPart F (α := α) (⊤ : Finpartition s) = deltaId F (α := α) s := by
  funext x
  rw [deltaPart_apply, deltaId_apply]
  have hparts : (⊤ : Finpartition s).parts = {s} := parts_top_eq_singleton hs
  have hs_mem : s ∈ (⊤ : Finpartition s).parts := by rw [hparts]; simp
  let j₀ : (⊤ : Finpartition s).parts := ⟨s, hs_mem⟩
  rw [Finset.prod_eq_single j₀]
  · simp [j₀, deltaSet_apply]
  · intro J _ hJ
    exfalso
    apply hJ
    apply Subtype.ext
    exact Finset.mem_singleton.mp (hparts ▸ J.2)
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem eq_bot_of_card_two_ne_top {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (hs : s.card = 2) {P : Finpartition s} (hP : P ≠ ⊤) : P = ⊥ := by
  apply Finpartition.ext
  rw [Finpartition.parts_bot]
  ext K
  rw [Finset.mem_map]
  constructor
  · intro hK
    have hKne : K.Nonempty := P.nonempty_of_mem_parts hK
    have hKsub : K ⊆ s := P.subset hK
    have hKne_s : K ≠ s := fun h => hP (eq_top_of_mem_parts (h ▸ hK))
    have hKlt : K.card < s.card := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hKsub, hKne_s⟩)
    have hK1 : K.card = 1 := by have := hKne.card_pos; omega
    rcases Finset.card_eq_one.mp hK1 with ⟨a, rfl⟩
    exact ⟨a, hKsub (Finset.mem_singleton_self a), rfl⟩
  · rintro ⟨a, ha, rfl⟩
    rcases P.exists_mem ha with ⟨L, hL, haL⟩
    have hLsub : L ⊆ s := P.subset hL
    have hLne_s : L ≠ s := fun h => hP (eq_top_of_mem_parts (h ▸ hL))
    have hLlt : L.card < s.card := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hLsub, hLne_s⟩)
    have hL1 : L.card = 1 := by have := Finset.Nonempty.card_pos ⟨a, haL⟩; omega
    rcases Finset.card_eq_one.mp hL1 with ⟨b, rfl⟩
    have hab : a = b := Finset.mem_singleton.mp haL
    rwa [hab]

private theorem not_avoid_le_of_mem_R_comp {ι : Type*} [DecidableEq ι] {s J : Finset ι}
    {P : Finpartition s} (hJP : J ∈ P.parts)
    {R : Finset (Finpartition s)} (hNotLe : ∀ Q ∈ R, ¬(P ≤ Q))
    {Q' : Finpartition (s \ J)} (hQ' : Q' ∈ R_comp R J) :
    ¬(P.avoid J ≤ Q') := by
  rcases mem_R_comp.mp hQ' with ⟨Q, hQR, hJQ, rfl⟩
  intro hle
  apply hNotLe Q hQR
  intro K hKP
  by_cases hKJ : K = J
  · exact ⟨J, hJQ, hKJ.subset⟩
  · have hKavoid : K ∈ (P.avoid J).parts := by
      rw [parts_avoid_of_mem hJP]
      exact Finset.mem_erase.mpr ⟨hKJ, hKP⟩
    rcases hle hKavoid with ⟨L, hLQ, hKL⟩
    rw [parts_avoid_of_mem hJQ] at hLQ
    exact ⟨L, (Finset.mem_erase.mp hLQ).2, hKL⟩

private theorem two_le_card_sdiff_of_R_comp_nonempty {ι : Type*} [DecidableEq ι]
    {s J : Finset ι} {P : Finpartition s} (hJP : J ∈ P.parts) (hP : P ≠ ⊤)
    {R : Finset (Finpartition s)} (hNotLe : ∀ Q ∈ R, ¬(P ≤ Q))
    (hcomp : (R_comp R J).Nonempty) :
    2 ≤ (s \ J).card := by
  have hJsub : J ⊆ s := P.subset hJP
  have hJne_s : J ≠ s := fun h => hP (eq_top_of_mem_parts (h ▸ hJP))
  have hsdiff_ne : (s \ J).Nonempty :=
    Finset.sdiff_nonempty.mpr fun h => hJne_s (hJsub.antisymm h)
  by_contra hlt
  have hcard1 : (s \ J).card = 1 := by
    have := hsdiff_ne.card_pos
    omega
  rcases hcomp with ⟨Q', hQ'⟩
  apply not_avoid_le_of_mem_R_comp hJP hNotLe hQ'
  intro K hK
  rcases Q'.parts_nonempty hsdiff_ne.ne_empty with ⟨L, hL⟩
  have hLsub : L ⊆ s \ J := Q'.subset hL
  have hLne : L.Nonempty := Q'.nonempty_of_mem_parts hL
  have hLeq : L = s \ J := Finset.eq_of_subset_of_card_le hLsub (by have := hLne.card_pos; omega)
  exact ⟨L, hL, hLeq ▸ (P.avoid J).subset hK⟩

private theorem not_mem_span_of_rRank_gt {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    {F : Type*} [Field F] {t : Finset ι} (ht : t.Nonempty)
    {R' : Finset (Finpartition t)} {r : ℕ}
    (A : Fin r → Tensor X F t) (hA : ∀ i, HasRRankOne R' (A i))
    {T : Tensor X F t} (hlt : r < rRank R' T) :
    T ∉ Submodule.span F (Set.range A) := by
  intro hmem
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  rcases hmem with ⟨c, hc⟩
  have hle : HasRRankLe R' r T := by
    rw [hasRRankLe_def]
    refine ⟨fun i => c i • A i, fun i => hasRRankOne_smul ht (c i) (hA i), hc.symm⟩
  have hrank : rRank R' T ≤ r := rRank_le_of_hasRRankLe hle
  omega

private theorem jMax_union_singleton_eq {ι : Type*} [LinearOrder ι] {s : Finset ι}
    (hs : s.Nonempty) {P : Finpartition s} {R : Finset (Finpartition s)} (hR : R.Nonempty)
    (hCase2 : ∀ J₀ ∈ P.parts, ∃ Q ∈ R, ∃ K ∈ Q.parts, J₀ ⊂ K) :
    jMax (R ∪ {P}) (hR.mono Finset.subset_union_left) hs = jMax R hR hs := by
  apply subsetKey_injective
  apply le_antisymm
  · have hmem := jMax_mem (R ∪ {P}) (hR.mono Finset.subset_union_left) hs
    rcases mem_allParts.mp hmem with ⟨Q, hQ, hLQ⟩
    rcases Finset.mem_union.mp hQ with hQR | hQP
    · exact subsetKey_le_jMax R hR hs (mem_allParts.mpr ⟨Q, hQR, hLQ⟩)
    · rw [Finset.mem_singleton.mp hQP] at hLQ
      rcases hCase2 _ hLQ with ⟨Q', hQ'R, K, hKQ', hssub⟩
      exact (le_of_lt (subsetKey_lt_of_card_lt (Finset.card_lt_card hssub))).trans
        (subsetKey_le_jMax R hR hs (mem_allParts.mpr ⟨Q', hQ'R, hKQ'⟩))
  · refine subsetKey_le_jMax (R ∪ {P}) (hR.mono Finset.subset_union_left) hs ?_
    rcases mem_allParts.mp (jMax_mem R hR hs) with ⟨Q, hQR, hJQ⟩
    exact mem_allParts.mpr ⟨Q, Finset.mem_union_left _ hQR, hJQ⟩

private theorem jMax_R_prime_lt {ι : Type*} [LinearOrder ι] {s : Finset ι}
    (hs : s.Nonempty) {R : Finset (Finpartition s)} (hR : R.Nonempty)
    {J : Finset ι} (hJeq : J = jMax R hR hs) (hJ : J ⊆ s) (hJ2 : 2 ≤ J.card) :
    subsetKey (jMax (R_prime R J hJ) (R_prime_nonempty hJ hJ2 hR) hs) < subsetKey J := by
  have hJeq' : J = jMax (R ∪ R) (hR.mono Finset.subset_union_left) hs := by
    simpa [Finset.union_idempotent] using hJeq
  have hlt := jMax_R_prime_union_lt (R₁ := R) (R₂ := R) hR hs hJeq' hJ hJ2
  simpa [Finset.union_idempotent] using hlt

private theorem inner_bound_to_cExp {n k₀ d m : ℕ}
    (hd : 3 ≤ d) (hk₀ : 2 ≤ k₀) (hm : m + 1 ≤ 2 ^ d)
    (h : (n : ℝ) ^ cExp (d - 1) ≤ (3 : ℝ) ^ threePowHalf m * (k₀ : ℝ) ^ (3 ^ m)) :
    (n : ℝ) ^ cExp d ≤ (k₀ : ℝ) := by
  have hk0_ge1 : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ k₀)
  have h3_le : (3 : ℝ) ≤ (k₀ : ℝ) ^ (2 : ℕ) := by
    have : 3 ≤ k₀ ^ 2 := by nlinarith
    exact_mod_cast this
  have hexp_le : 2 * threePowHalf m + 3 ^ m ≤ 3 ^ (2 ^ d) := by
    have h1 := two_mul_threePowHalf_add_one m
    have h2 : 3 ^ (m + 1) ≤ 3 ^ (2 ^ d) := Nat.pow_le_pow_right (by omega) hm
    have h3 : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ, mul_comm]
    omega
  have hpow_le : (n : ℝ) ^ cExp (d - 1) ≤ (k₀ : ℝ) ^ (3 ^ (2 ^ d)) := by
    calc
      (n : ℝ) ^ cExp (d - 1)
          ≤ (3 : ℝ) ^ threePowHalf m * (k₀ : ℝ) ^ (3 ^ m) := h
      _ ≤ ((k₀ : ℝ) ^ (2 : ℕ)) ^ threePowHalf m * (k₀ : ℝ) ^ (3 ^ m) := by
            gcongr
      _ = (k₀ : ℝ) ^ (2 * threePowHalf m + 3 ^ m) := by
            rw [← pow_mul, ← pow_add]
      _ ≤ (k₀ : ℝ) ^ (3 ^ (2 ^ d)) :=
            pow_le_pow_right₀ hk0_ge1 hexp_le
  let e : ℝ := (3 : ℝ) ^ (-(2 ^ d : ℤ))
  have he_pos : 0 ≤ e := by positivity
  have hraised := Real.rpow_le_rpow (by positivity) hpow_le he_pos
  have hlhs : ((n : ℝ) ^ cExp (d - 1)) ^ e = (n : ℝ) ^ cExp d := by
    rw [← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    rw [cExp_def, cExp_def, show d - 1 + 1 = d by omega]
    change (3 : ℝ) ^ (-(2 ^ d : ℤ)) * (3 : ℝ) ^ (-(2 ^ d : ℤ)) = (3 : ℝ) ^ (-(2 ^ (d + 1) : ℤ))
    rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 1
    rw [pow_succ]
    ring
  have hrhs : ((k₀ : ℝ) ^ (3 ^ (2 ^ d))) ^ e = (k₀ : ℝ) := by
    rw [← Real.rpow_natCast (k₀ : ℝ) (3 ^ (2 ^ d)), ← Real.rpow_mul (Nat.cast_nonneg k₀)]
    have hmul : ((3 ^ (2 ^ d) : ℕ) : ℝ) * e = 1 := by
      have hcast : ((3 ^ (2 ^ d) : ℕ) : ℝ) = (3 : ℝ) ^ (2 ^ d : ℤ) := by
        rw [show (2 ^ d : ℤ) = ((2 ^ d : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
        norm_cast
      rw [hcast]
      change (3 : ℝ) ^ (2 ^ d : ℤ) * (3 : ℝ) ^ (-(2 ^ d : ℤ)) = 1
      rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
    rw [hmul, Real.rpow_one]
  rwa [hlhs, hrhs] at hraised

private theorem real_rpow_le_of_sq_ge {n k : ℕ} (h : n ≤ k ^ 2) :
    (n : ℝ) ^ (1 / 2 : ℝ) ≤ (k : ℝ) := by
  have hreal : (n : ℝ) ≤ (k : ℝ) ^ (2 : ℕ) := by exact_mod_cast h
  have hraised := Real.rpow_le_rpow (Nat.cast_nonneg n) hreal (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hrhs : ((k : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = (k : ℝ) := by
    rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg k)]
    norm_num
  rwa [hrhs] at hraised

end DiagonalBoundHelpers

section DiagonalBoundTheorem

/-- General subset form of Theorem 1.4: for any finite linearly ordered coordinate set `s` of
cardinality `|s| ≥ 2`, any partition `P` of `s`, and any nonempty partition family `R` such that
`P` is not finer than any partition in `R`, we have
`|α| ^ c(|s|) ≤ rRank R (deltaPart F P)`. -/
theorem diagonal_bound_subset
    {ι : Type*} [LinearOrder ι] {s : Finset ι} (hs : 2 ≤ s.card)
    (P : Finpartition s) {R : Finset (Finpartition s)} (hR : R.Nonempty)
    (hNotLe : ∀ Q ∈ R, ¬(P ≤ Q))
    {F : Type*} [Field F] {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] :
    (Fintype.card α : ℝ) ^ cExp s.card ≤ (rRank R (deltaPart F (α := α) P) : ℝ) := by
  -- Strong induction on `d = s.card`.
  have hmain :
      ∀ (d : ℕ), 2 ≤ d →
        ∀ (s : Finset ι), s.card = d →
          ∀ (P : Finpartition s) (R : Finset (Finpartition s)),
            R.Nonempty → (∀ Q ∈ R, ¬(P ≤ Q)) →
            (Fintype.card α : ℝ) ^ cExp d ≤ (rRank R (deltaPart F (α := α) P) : ℝ) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ihOuter =>
      intro hd s hscard P R hR hNotLe
      have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
      have hs2 : 2 ≤ s.card := by omega
      have hcard_pos : 1 ≤ Fintype.card α := Fintype.card_pos
      have hn_ge1 : (1 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hcard_pos
      -- Handle `|α| = 1`.
      by_cases hα1 : Fintype.card α = 1
      · have hr_ne : rRank R (deltaPart F (α := α) P) ≠ 0 := by
          intro h0
          exact deltaPart_ne_zero P ((rRank_eq_zero_iff hsne hR _).mp h0)
        have hr_ge1 : (1 : ℝ) ≤ (rRank R (deltaPart F (α := α) P) : ℝ) := by
          exact_mod_cast (Nat.pos_of_ne_zero hr_ne)
        rw [hα1, Nat.cast_one, Real.one_rpow]
        exact hr_ge1
      have hα2 : 2 ≤ Fintype.card α := by omega
      -- Handle `P = ⊤`.
      by_cases hPtop : P = ⊤
      · subst hPtop
        have htop_notMem : (⊤ : Finpartition s) ∉ R := fun htop => hNotLe ⊤ htop le_rfl
        have hlin : Fintype.card α ≤ rRank R (deltaPart F (α := α) (⊤ : Finpartition s)) := by
          rw [deltaPart_top_eq_deltaId hsne]
          exact rRank_deltaId_ge hs2 hR htop_notMem
        calc
          (Fintype.card α : ℝ) ^ cExp d
              ≤ (Fintype.card α : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hn_ge1 (cExp_le_one d)
          _ = (Fintype.card α : ℝ) := Real.rpow_one _
          _ ≤ (rRank R (deltaPart F (α := α) (⊤ : Finpartition s)) : ℝ) := by exact_mod_cast hlin
      -- Handle `d = 2` and `P ≠ ⊤`: impossible since then `P = ⊥`.
      by_cases hd2 : d = 2
      · exfalso
        have hPbot : P = ⊥ := eq_bot_of_card_two_ne_top (by omega) hPtop
        rcases hR with ⟨Q, hQ⟩
        exact hNotLe Q hQ (hPbot ▸ bot_le)
      have hd3 : 3 ≤ d := by omega
      -- Inner strong induction on `m = jMaxIndex s (jMax R hR hsne)`.
      have hInner :
          ∀ (m : ℕ) (R' : Finset (Finpartition s)) (hR' : R'.Nonempty),
            (∀ Q ∈ R', ¬(P ≤ Q)) →
            jMaxIndex s (jMax R' hR' hsne) = m →
            (Fintype.card α : ℝ) ^ cExp (d - 1) ≤
              (3 : ℝ) ^ threePowHalf m *
                (rRank R' (deltaPart F (α := α) P) : ℝ) ^ (3 ^ m) := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ihInner =>
          intro R' hR' hNotLe' hm
          set k₀ := rRank R' (deltaPart F (α := α) P)
          have hk₀2 : 2 ≤ k₀ := two_le_rRank_deltaPart_of_not_le hR' hNotLe' hα2
          have hk₀1 : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ k₀)
          have hlift : (k₀ : ℝ) ≤ (3 : ℝ) ^ threePowHalf m * (k₀ : ℝ) ^ (3 ^ m) := by
            have h3ge : (1 : ℝ) ≤ (3 : ℝ) ^ threePowHalf m :=
              one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
            have hkge : (k₀ : ℝ) ≤ (k₀ : ℝ) ^ (3 ^ m) := by
              calc
                (k₀ : ℝ) = (k₀ : ℝ) ^ (1 : ℕ) := (pow_one _).symm
                _ ≤ (k₀ : ℝ) ^ (3 ^ m) :=
                      pow_le_pow_right₀ hk₀1 (Nat.one_le_pow _ _ (by omega))
            nlinarith
          have htop_notMem : (⊤ : Finpartition s) ∉ R' :=
            fun htop => hNotLe' ⊤ htop le_top
          -- Distinguish Case 1 and Case 2.
          by_cases hCase1 : ∃ J ∈ P.parts, ∀ Q ∈ R', ∀ K ∈ Q.parts, ¬(J ⊂ K)
          · -- Case 1: some part `J ∈ P.parts` is not strictly contained in any part of `R'`.
            rcases hCase1 with ⟨J, hJP, hNotSSub⟩
            have hJsub : J ⊆ s := P.subset hJP
            have hJne : J.Nonempty := P.nonempty_of_mem_parts hJP
            have hJne_s : J ≠ s := fun h => hPtop (eq_top_of_mem_parts (h ▸ hJP))
            have hsdiff_card : (s \ J).card = d - J.card := by
              rw [Finset.card_sdiff_of_subset hJsub, hscard]
            have hJpos : 1 ≤ J.card := hJne.card_pos
            by_cases hJ1 : J.card = 1
            · -- Subcase 1a: `J` is a singleton, hence common to all `Q ∈ R'`.
              have hCommon : ∀ Q ∈ R', J ∈ Q.parts := by
                intro Q hQR
                rcases Finset.card_eq_one.mp hJ1 with ⟨j, rfl⟩
                rcases Q.exists_mem (hJsub (Finset.mem_singleton_self j)) with ⟨K, hK, hjK⟩
                have hsubK : ({j} : Finset ι) ⊆ K := Finset.singleton_subset_iff.mpr hjK
                have heqK : ({j} : Finset ι) = K := by
                  by_contra hne
                  exact hNotSSub Q hQR K hK (ssubset_iff_subset_ne.mpr ⟨hsubK, hne⟩)
                exact heqK ▸ hK
              have hRcomp_ne : (R_comp R' J).Nonempty := by
                rcases hR' with ⟨Q, hQR⟩
                exact ⟨Q.avoid J, mem_R_comp.mpr ⟨Q, hQR, hCommon Q hQR, rfl⟩⟩
              have hih := ihOuter (d - 1) (by omega) (by omega) (s \ J) (by omega)
                (P.avoid J) (R_comp R' J) hRcomp_ne
                (fun Q' hQ' => not_avoid_le_of_mem_R_comp hJP hNotLe' hQ')
              have hred : rRank (R_comp R' J) (deltaPart F (α := α) (P.avoid J)) ≤ k₀ :=
                example4_common_part_reduction hJP hJne_s hR' hCommon
              have hred_real :
                  (rRank (R_comp R' J) (deltaPart F (α := α) (P.avoid J)) : ℝ) ≤ (k₀ : ℝ) := by
                exact_mod_cast hred
              exact (hih.trans hred_real).trans hlift
            · have hJ2 : 2 ≤ J.card := by omega
              by_cases hRcomp_empty : R_comp R' J = ∅
              · -- Subcase 1b: `J` is not contained in any part of any `Q ∈ R'`.
                have hNotSub : ∀ Q ∈ R', ∀ K ∈ Q.parts, ¬(J ⊆ K) := by
                  intro Q hQR K hKQ hJK
                  have heq : J = K := by
                    by_contra hne
                    exact hNotSSub Q hQR K hKQ (ssubset_iff_subset_ne.mpr ⟨hJK, hne⟩)
                  have hmem : Q.avoid J ∈ R_comp R' J :=
                    mem_R_comp.mpr ⟨Q, hQR, heq ▸ hKQ, rfl⟩
                  rw [hRcomp_empty] at hmem
                  exact Finset.notMem_empty _ hmem
                have hlin : Fintype.card α ≤ k₀ :=
                  example3_not_contained_part_lower_bound hR' hJP hNotSub
                have hk_ge : (Fintype.card α : ℝ) ^ cExp (d - 1) ≤ (k₀ : ℝ) := by
                  calc
                    (Fintype.card α : ℝ) ^ cExp (d - 1)
                        ≤ (Fintype.card α : ℝ) ^ (1 : ℝ) :=
                          Real.rpow_le_rpow_of_exponent_le hn_ge1 (cExp_le_one (d - 1))
                    _ = (Fintype.card α : ℝ) := Real.rpow_one _
                    _ ≤ (k₀ : ℝ) := by exact_mod_cast hlin
                exact hk_ge.trans hlift
              · -- Subcase 1c: `2 ≤ J.card` and `(R_comp R' J).Nonempty`.
                have hRcomp_ne : (R_comp R' J).Nonempty :=
                  Finset.nonempty_iff_ne_empty.mpr hRcomp_empty
                have hsdiff2 : 2 ≤ (s \ J).card :=
                  two_le_card_sdiff_of_R_comp_nonempty hJP hPtop hNotLe' hRcomp_ne
                have hsdiff_lt : (s \ J).card < d := by omega
                have hih := ihOuter (s \ J).card hsdiff_lt hsdiff2 (s \ J) rfl
                  (P.avoid J) (R_comp R' J) hRcomp_ne
                  (fun Q' hQ' => not_avoid_le_of_mem_R_comp hJP hNotLe' hQ')
                have hcExp_le : cExp (d - 1) ≤ cExp (s \ J).card :=
                  cExp_antitone (by omega)
                have hcomp_bound :
                    (Fintype.card α : ℝ) ^ cExp (d - 1) ≤
                      (rRank (R_comp R' J) (deltaPart F (α := α) (P.avoid J)) : ℝ) :=
                  (Real.rpow_le_rpow_of_exponent_le hn_ge1 hcExp_le).trans hih
                have hk_ge : (Fintype.card α : ℝ) ^ cExp (d - 1) ≤ (k₀ : ℝ) := by
                  by_contra hlt
                  push Not at hlt
                  have hlt_comp :
                      k₀ < rRank (R_comp R' J) (deltaPart F (α := α) (P.avoid J)) := by
                    have : (k₀ : ℝ) <
                        (rRank (R_comp R' J) (deltaPart F (α := α) (P.avoid J)) : ℝ) :=
                      hlt.trans_le hcomp_bound
                    exact_mod_cast this
                  rcases exists_split_decomp hJsub
                      (hasRRankLe_rRank hsne hR' (deltaPart F (α := α) P)) with
                    ⟨r, s', A, B, F_, hrs, _, hA, hF_, hsplit⟩
                  have hsdiff_ne : (s \ J).Nonempty := Finset.card_pos.mp (by omega)
                  have hNotSpan :
                      deltaPart F (α := α) (P.avoid J) ∉ Submodule.span F (Set.range A) :=
                    not_mem_span_of_rRank_gt hsdiff_ne A hA (by omega)
                  rcases exists_annihilator_supported (X := ∀ _ : ↥(s \ J), α)
                      A (deltaPart F (α := α) (P.avoid J)) hNotSpan with
                    ⟨U, u, hUcard, hsupp, hann, hdot⟩
                  have hcontract :
                      deltaId F (α := α) J =
                        ∑ p : Fin s' × U, u p.2.1 • slice hJsub (F_ p.1) p.2.1 := by
                    funext z
                    have hlhs_c :
                        ∑ y : ∀ _ : ↥(s \ J), α,
                            u y * deltaPart F (α := α) P (glue (X := fun _ => α) hJsub y z) =
                          deltaId F (α := α) J z := by
                      calc
                        ∑ y : ∀ _ : ↥(s \ J), α,
                            u y * deltaPart F (α := α) P (glue (X := fun _ => α) hJsub y z)
                            = ∑ y : ∀ _ : ↥(s \ J), α,
                                (u y * deltaPart F (α := α) (P.avoid J) y) *
                                  deltaSet F (α := α) J z := by
                              refine Finset.sum_congr rfl fun y _ => ?_
                              rw [deltaPart_eq_mulSplit hJP, mulSplit_glue, mul_assoc]
                        _ = (∑ y : ∀ _ : ↥(s \ J), α,
                              u y * deltaPart F (α := α) (P.avoid J) y) *
                              deltaSet F (α := α) J z := (Finset.sum_mul _ _ _).symm
                        _ = deltaId F (α := α) J z := by
                              rw [hdot, one_mul, deltaSet_apply, deltaId_apply]
                    have hrhs_c :
                        ∑ y : ∀ _ : ↥(s \ J), α,
                            u y * deltaPart F (α := α) P (glue (X := fun _ => α) hJsub y z) =
                          (∑ p : Fin s' × U, u p.2.1 • slice hJsub (F_ p.1) p.2.1) z := by
                      calc
                        ∑ y : ∀ _ : ↥(s \ J), α,
                            u y * deltaPart F (α := α) P (glue (X := fun _ => α) hJsub y z)
                            = (∑ y, u y * (∑ i : Fin r,
                                mulSplit hJsub (A i) (B i) (glue (X := fun _ => α) hJsub y z))) +
                              (∑ y, u y * (∑ i : Fin s',
                                F_ i (glue (X := fun _ => α) hJsub y z))) := by
                              rw [← Finset.sum_add_distrib]
                              refine Finset.sum_congr rfl fun y _ => ?_
                              rw [hsplit, Pi.add_apply, Finset.sum_apply, Finset.sum_apply, mul_add]
                        _ = (∑ i : Fin r, (∑ y, u y * A i y) * B i z) +
                            (∑ i : Fin s', ∑ y, u y * F_ i (glue (X := fun _ => α) hJsub y z)) := by
                              congr 1
                              · calc
                                  ∑ y, u y * (∑ i : Fin r,
                                      mulSplit hJsub (A i) (B i)
                                        (glue (X := fun _ => α) hJsub y z))
                                      = ∑ y, ∑ i : Fin r, (u y * A i y) * B i z := by
                                        refine Finset.sum_congr rfl fun y _ => ?_
                                        rw [Finset.mul_sum]
                                        refine Finset.sum_congr rfl fun i _ => ?_
                                        rw [mulSplit_glue, mul_assoc]
                                  _ = ∑ i : Fin r, ∑ y, (u y * A i y) * B i z := Finset.sum_comm
                                  _ = ∑ i : Fin r, (∑ y, u y * A i y) * B i z := by
                                        refine Finset.sum_congr rfl fun i _ =>
                                          (Finset.sum_mul _ _ _).symm
                              · calc
                                  ∑ y, u y * (∑ i : Fin s',
                                      F_ i (glue (X := fun _ => α) hJsub y z))
                                      = ∑ y, ∑ i : Fin s',
                                          u y * F_ i (glue (X := fun _ => α) hJsub y z) := by
                                        refine Finset.sum_congr rfl fun y _ => Finset.mul_sum _ _ _
                                  _ = ∑ i : Fin s',
                                        ∑ y, u y * F_ i (glue (X := fun _ => α) hJsub y z) :=
                                        Finset.sum_comm
                        _ = 0 + ∑ i : Fin s', ∑ y ∈ U, u y * slice hJsub (F_ i) y z := by
                              congr 1
                              · exact Finset.sum_eq_zero fun i _ => by rw [hann i, zero_mul]
                              · refine Finset.sum_congr rfl fun i _ => ?_
                                simp_rw [slice_apply]
                                refine (Finset.sum_subset (Finset.subset_univ U) ?_).symm
                                intro y _ hy
                                simp [hsupp y hy]
                        _ = ∑ i : Fin s', ∑ y : U, u y.1 * slice hJsub (F_ i) y.1 z := by
                              rw [zero_add]
                              refine Finset.sum_congr rfl fun i _ =>
                                (Finset.sum_coe_sort U _).symm
                        _ = (∑ p : Fin s' × U, u p.2.1 • slice hJsub (F_ p.1) p.2.1) z := by
                              rw [Finset.sum_apply, Fintype.sum_prod_type]
                              simp [Pi.smul_apply, smul_eq_mul]
                    exact hlhs_c.symm.trans hrhs_c
                  have hterm_rank : ∀ p : Fin s' × U,
                      HasRRankOne (R_pr J) (u p.2.1 • slice hJsub (F_ p.1) p.2.1) := by
                    intro p
                    rcases (hasRRankOne_def _ _).mp (hF_ p.1) with ⟨Q, hQminus, hQF⟩
                    rcases mem_R_minus.mp hQminus with ⟨hQR', hJnotQ⟩
                    have hNotSubQ : ∀ K ∈ Q.parts, ¬(J ⊆ K) := by
                      intro K hKQ hJK
                      have hne : J ≠ K := fun h => hJnotQ (h ▸ hKQ)
                      exact hNotSSub Q hQR' K hKQ (ssubset_iff_subset_ne.mpr ⟨hJK, hne⟩)
                    exact hasRRankOne_smul hJne (u p.2.1)
                      (slice_hasRRankOne_R_pr_of_not_contained hJsub hJne hNotSubQ hQF p.2.1)
                  have hle_pr : HasRRankLe (R_pr J) (s' * U.card) (deltaId F (α := α) J) := by
                    have hcard : (Finset.univ : Finset (Fin s' × U)).card = s' * U.card := by
                      simp [Fintype.card_prod, Fintype.card_coe]
                    rw [← hcard, hcontract]
                    exact hasRRankLe_sum Finset.univ _ fun p _ => hterm_rank p
                  have hα_le : Fintype.card α ≤ k₀ ^ 2 := by
                    have h1 : Fintype.card α ≤ s' * U.card :=
                      hasRRankLe_R_pr_deltaId_ge hJ2 hle_pr
                    have h2 : s' * U.card ≤ s' * (r + 1) := Nat.mul_le_mul_left s' hUcard
                    have h3 : s' * (r + 1) ≤ k₀ ^ 2 := by
                      by_cases hs'0 : s' = 0
                      · subst hs'0; simp
                      · have : r + 1 ≤ k₀ := by omega
                        have : s' ≤ k₀ := by omega
                        nlinarith
                    omega
                  have hhalf : (Fintype.card α : ℝ) ^ (1 / 2 : ℝ) ≤ (k₀ : ℝ) :=
                    real_rpow_le_of_sq_ge hα_le
                  have hcontra : (Fintype.card α : ℝ) ^ cExp (d - 1) ≤ (k₀ : ℝ) :=
                    (Real.rpow_le_rpow_of_exponent_le hn_ge1 (cExp_le_half (d - 1))).trans hhalf
                  linarith
                exact hk_ge.trans hlift
          · -- Case 2: every part of `P` is strictly contained in some part of `R'`.
            push Not at hCase1
            let J := jMax R' hR' hsne
            have hJsub : J ⊆ s := jMax_subset hR' hsne
            have hJ2 : 2 ≤ J.card := by
              rcases P.parts_nonempty hsne.ne_empty with ⟨J₀, hJ₀P⟩
              rcases hCase1 J₀ hJ₀P with ⟨Q, hQR', K, hKQ, hssub⟩
              have hK2 : 2 ≤ K.card := by
                have := (P.nonempty_of_mem_parts hJ₀P).card_pos
                have := Finset.card_lt_card hssub
                omega
              have hKJ : K.card ≤ J.card :=
                card_le_of_subsetKey_le
                  (subsetKey_le_jMax R' hR' hsne (mem_allParts.mpr ⟨Q, hQR', hKQ⟩))
              omega
            have hJlt : J.card < s.card := by
              have hJle : J.card ≤ s.card := Finset.card_le_card hJsub
              have hJne_s : J ≠ s := by
                intro hJs
                rcases mem_allParts.mp (jMax_mem R' hR' hsne) with ⟨Q, hQR', hJQ⟩
                have hsQ : s ∈ Q.parts := Eq.subst (motive := fun K => K ∈ Q.parts) hJs hJQ
                have hQtop : Q = ⊤ := eq_top_of_mem_parts hsQ
                exact htop_notMem (hQtop ▸ hQR')
              exact lt_of_le_of_ne hJle fun hcard =>
                hJne_s (Finset.eq_of_subset_of_card_le hJsub (le_of_eq hcard.symm))
            have hJeq_union :
                J = jMax (R' ∪ {P}) (hR'.mono Finset.subset_union_left) hsne :=
              (jMax_union_singleton_eq hsne hR' hCase1).symm
            have hJnotP : J ∉ P.parts := by
              intro hJP
              rcases hCase1 J hJP with ⟨Q, hQR', K, hKQ, hssub⟩
              have hlt := Finset.card_lt_card hssub
              have hle : K.card ≤ J.card := card_le_of_subsetKey_le
                (subsetKey_le_jMax R' hR' hsne (mem_allParts.mpr ⟨Q, hQR', hKQ⟩))
              omega
            have hF₂ : HasRRankOne (R_minus ({P} : Finset (Finpartition s)) J)
                (deltaPart F (α := α) P) :=
              (hasRRankOne_def _ _).mpr ⟨P, mem_R_minus.mpr ⟨Finset.mem_singleton_self P, hJnotP⟩,
                hasPartRankOne_deltaPart P⟩
            rcases exists_split_decomp hJsub
                (hasRRankLe_rRank hsne hR' (deltaPart F (α := α) P)) with
              ⟨r₁, s₁, A₁, B₁, F₁, hrs₁, hli₁, hA₁, hF₁, hsplit₁⟩
            have hIndep : LinearIndependent F
                (Fin.append A₁ (Fin.elim0 : Fin 0 → Tensor (fun _ => α) F (s \ J))) := by
              have heq : Fin.append A₁ (Fin.elim0 : Fin 0 → Tensor (fun _ => α) F (s \ J)) =
                  A₁ ∘ finCongr (add_zero r₁) := by
                funext i
                have hi : i = Fin.castAdd 0 (finCongr (add_zero r₁) i) := by
                  ext; simp
                rw [hi, Fin.append_left]
                rfl
              rw [heq]
              exact hli₁.comp _ (finCongr (add_zero r₁)).injective
            have hfrag :
                rRank (R_prime R' J hJsub) (deltaPart F (α := α) P) ≤
                  k₀ * ((k₀ + 1) ^ 2 + 1) :=
              fragmentation_rank_bound hs2 hR' hJeq_union hJsub
                A₁ B₁ F₁ Fin.elim0 Fin.elim0 (fun _ : Fin 1 => deltaPart F (α := α) P)
                (deltaPart F (α := α) P) hsplit₁ (by simp) hIndep hA₁ hF₁
                (fun _ => hF₂) hrs₁ (by omega)
            set R'' := R_prime R' J hJsub
            have hR'' : R''.Nonempty := R_prime_nonempty hJsub hJ2 hR'
            have hNotLe'' : ∀ Q' ∈ R'', ¬(P ≤ Q') := by
              intro Q' hQ' hPQ'
              rcases (familyRefines_def _ _).mp (familyRefines_R_prime hJsub R') Q' hQ' with
                ⟨Q, hQR', hQ'Q⟩
              exact hNotLe' Q hQR' (hPQ'.trans hQ'Q)
            have hkey_lt : subsetKey (jMax R'' hR'' hsne) < subsetKey J :=
              jMax_R_prime_lt hsne hR' rfl hJsub hJ2
            set m' := jMaxIndex s (jMax R'' hR'' hsne)
            have hm'_lt : m' < m := by
              rw [← hm]
              exact jMaxIndex_lt_of_subsetKey_lt hJsub hJ2 hJlt hkey_lt
            have hk₁_le : rRank R'' (deltaPart F (α := α) P) ≤ 3 * k₀ ^ 3 :=
              hfrag.trans (by nlinarith)
            have hIH := ihInner m' hm'_lt R'' hR'' hNotLe'' rfl
            have hk₁_real : (rRank R'' (deltaPart F (α := α) P) : ℝ) ≤ 3 * (k₀ : ℝ) ^ 3 := by
              exact_mod_cast hk₁_le
            have hm_pos : 1 ≤ m := by omega
            have hm'_le : m' ≤ m - 1 := by omega
            have hbase_ge1 : (1 : ℝ) ≤ 3 * (k₀ : ℝ) ^ 3 := by
              have : 1 ≤ k₀ ^ 3 := Nat.one_le_pow _ _ (by omega)
              have : (1 : ℝ) ≤ (k₀ : ℝ) ^ 3 := by exact_mod_cast this
              linarith
            calc
              (Fintype.card α : ℝ) ^ cExp (d - 1)
                  ≤ (3 : ℝ) ^ threePowHalf m' *
                      (rRank R'' (deltaPart F (α := α) P) : ℝ) ^ (3 ^ m') := hIH
              _ ≤ (3 : ℝ) ^ threePowHalf m' * (3 * (k₀ : ℝ) ^ 3) ^ (3 ^ m') := by
                    gcongr
              _ ≤ (3 : ℝ) ^ threePowHalf (m - 1) * (3 * (k₀ : ℝ) ^ 3) ^ (3 ^ (m - 1)) :=
                    mul_le_mul
                      (pow_le_pow_right₀ (by norm_num) (threePowHalf_mono hm'_le))
                      (pow_le_pow_right₀ hbase_ge1 (Nat.pow_le_pow_right (by omega) hm'_le))
                      (by positivity) (by positivity)
              _ = (3 : ℝ) ^ (threePowHalf (m - 1) + 3 ^ (m - 1)) *
                    (k₀ : ℝ) ^ (3 * 3 ^ (m - 1)) := by
                    rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
              _ = (3 : ℝ) ^ threePowHalf m * (k₀ : ℝ) ^ (3 ^ m) := by
                    rw [threePowHalf_add_pow (m - 1), show m - 1 + 1 = m by omega,
                      show 3 * 3 ^ (m - 1) = 3 ^ m by
                        rw [← pow_succ', show m - 1 + 1 = m by omega]]
      -- Conclude from `hInner` via `jMaxIndex_le`.
      set m := jMaxIndex s (jMax R hR hsne)
      have hm_bound : m + 1 ≤ 2 ^ d := by
        have hle := jMaxIndex_le (J := jMax R hR hsne) hs2
        rw [hscard] at hle
        omega
      exact inner_bound_to_cExp hd3 (two_le_rRank_deltaPart_of_not_le hR hNotLe hα2) hm_bound
        (hInner m R hR hNotLe rfl)
  exact hmain s.card hs s rfl P R hR hNotLe

/-- Theorem 1.4 (Diagonal bound theorem): for `d ≥ 2`, `n ≥ 1`, a partition `P` of `Fin d`, and
a nonempty family `R` of partitions of `Fin d` such that `P` is not finer than any partition in
`R`, the tensor `Δ_P` on `(Fin n)^d` satisfies `n ^ c(d) ≤ rRank R Δ_P` with
`c(d) = 3^(-2^(d+1))`. -/
theorem diagonal_bound_theorem
    {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (P : Finpartition (Finset.univ : Finset (Fin d)))
    {R : Finset (Finpartition (Finset.univ : Finset (Fin d)))} (hR : R.Nonempty)
    (hNotLe : ∀ Q ∈ R, ¬(P ≤ Q))
    {F : Type*} [Field F] :
    (n : ℝ) ^ cExp d ≤ (rRank R (deltaPart F (α := Fin n) P) : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hs : 2 ≤ (Finset.univ : Finset (Fin d)).card := by simpa using hd
  have h := diagonal_bound_subset hs P hR hNotLe (F := F) (α := Fin n)
  simpa using h

/-- Corollary 1.6: if `R₁` is a nonempty family of partitions of `Fin d` (`d ≥ 2`) and `R₂`
is not finer than `R₁` (which in particular implies `R₂` is nonempty), then there exists a tensor
`T` on `(Fin n)^d` (`n ≥ 1`) with `R₂`-rank equal to `1` and `R₁`-rank at least `n ^ c(d)`. -/
theorem diagonal_bound_corollary
    {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    {R₁ R₂ : Finset (Finpartition (Finset.univ : Finset (Fin d)))}
    (hR₁ : R₁.Nonempty) (hNotRef : ¬ FamilyRefines R₂ R₁)
    {F : Type*} [Field F] :
    ∃ T : Tensor (fun _ : Fin d => Fin n) F Finset.univ,
      rRank R₂ T = 1 ∧ (n : ℝ) ^ cExp d ≤ (rRank R₁ T : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [familyRefines_def] at hNotRef
  push Not at hNotRef
  rcases hNotRef with ⟨P, hPR₂, hNotLe⟩
  exact ⟨deltaPart F (α := Fin n) P,
    rRank_deltaPart_eq_one_of_le hPR₂ le_rfl,
    diagonal_bound_theorem hd hn P hR₁ hNotLe⟩

end DiagonalBoundTheorem

end

end Papers.arxiv_2310_11356
