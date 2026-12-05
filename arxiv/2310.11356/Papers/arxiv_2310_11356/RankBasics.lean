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

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2310_11356.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Order.Lattice.Nat

/-!
# Basic Properties of Partition-Induced Tensor Ranks

This module establishes the foundational API for `HasPartRankOne`, `HasRRankOne`, `HasRRankLe`,
and `rRank`, together with monotonicity of rank under family refinement, order properties of
partition families, diagonal tensor rank identities, auxiliary fragmented families, and the
decomposition splitting along a chosen coordinate subset. All results are proved under standard
Lean axioms.
-/

namespace Papers.arxiv_2310_11356

section PartAndRRankBasics

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} {F : Type*}

private theorem parts_top_of_nonempty {s : Finset ι} (hs : s.Nonempty) :
    (⊤ : Finpartition s).parts = {s} := by
  apply Finset.Subset.antisymm (Finpartition.parts_top_subset s)
  rcases (⊤ : Finpartition s).parts_nonempty hs.ne_empty with ⟨J, hJ⟩
  have hJs : J = s := Finset.mem_singleton.mp (Finpartition.parts_top_subset s hJ)
  exact Finset.singleton_subset_iff.mpr (hJs ▸ hJ)

public section

/-- The zero tensor has `{P}`-rank at most `1` on any nonempty coordinate set. -/
theorem hasPartRankOne_zero [CommMonoidWithZero F] {s : Finset ι} (hs : s.Nonempty)
    (P : Finpartition s) : HasPartRankOne P (0 : Tensor X F s) := by
  rw [hasPartRankOne_def]
  refine ⟨fun _ _ => 0, fun x => ?_⟩
  rcases P.parts_nonempty hs.ne_empty with ⟨J₀, hJ₀⟩
  symm
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨J₀, hJ₀⟩ : P.parts)) rfl

/-- Scaling a `{P}`-rank-at-most-`1` tensor preserves `{P}`-rank at most `1` on a nonempty
coordinate set. -/
theorem hasPartRankOne_smul [CommMonoid F] {s : Finset ι} (hs : s.Nonempty)
    {P : Finpartition s} {T : Tensor X F s} (c : F) (hT : HasPartRankOne P T) :
    HasPartRankOne P (c • T) := by
  rw [hasPartRankOne_def] at hT ⊢
  rcases hT with ⟨a, ha⟩
  rcases P.parts_nonempty hs.ne_empty with ⟨J₀, hJ₀⟩
  let j₀ : P.parts := ⟨J₀, hJ₀⟩
  refine ⟨fun J z => if J = j₀ then c * a J z else a J z, fun x => ?_⟩
  change c * T x = _
  rw [ha x, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
  simp only [↓reduceIte, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun J hJ => ?_
  have hne : J ≠ j₀ := (Finset.mem_erase.mp hJ).1
  simp [hne]

/-- If `P` refines `Q`, then every tensor of `{P}`-rank at most `1` has `{Q}`-rank at most `1`. -/
theorem hasPartRankOne_of_le [CommMonoid F] {s : Finset ι} {P Q : Finpartition s}
    (hPQ : P ≤ Q) {T : Tensor X F s} (hT : HasPartRankOne P T) :
    HasPartRankOne Q T := by
  rw [hasPartRankOne_def] at hT ⊢
  rcases hT with ⟨a, ha⟩
  have hex : ∀ J : P.parts, ∃ K : Q.parts, J.1 ⊆ K.1 := by
    intro J
    rcases hPQ J.2 with ⟨K, hK, hJK⟩
    exact ⟨⟨K, hK⟩, hJK⟩
  choose φ hφ using hex
  refine ⟨fun K z =>
      ∏ J : P.parts, if h : φ J = K then a J (restrict (h ▸ hφ J) z) else 1, fun x => ?_⟩
  rw [ha x, Finset.prod_comm]
  refine Finset.prod_congr rfl fun J _ => ?_
  rw [Finset.prod_eq_single (φ J)]
  · simp only [↓reduceDIte, restrict_restrict]
  · intro K _ hK
    simp [Ne.symm hK]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Every tensor on a nonempty coordinate set has `{⊤}`-rank at most `1`. -/
theorem hasPartRankOne_top [CommMonoid F] {s : Finset ι} (hs : s.Nonempty)
    (T : Tensor X F s) : HasPartRankOne (⊤ : Finpartition s) T := by
  rw [hasPartRankOne_def]
  have hparts : (⊤ : Finpartition s).parts = {s} := parts_top_of_nonempty hs
  have hs_mem : s ∈ (⊤ : Finpartition s).parts := by rw [hparts]; simp
  let j₀ : (⊤ : Finpartition s).parts := ⟨s, hs_mem⟩
  have hsub : ∀ J : (⊤ : Finpartition s).parts, s ⊆ J.1 := by
    intro J
    have hJ : J.1 = s := Finset.mem_singleton.mp (Finpartition.parts_top_subset s J.2)
    rw [hJ]
  refine ⟨fun J z => T (restrict (hsub J) z), fun x => ?_⟩
  rw [Finset.prod_eq_single j₀]
  · dsimp only
    rw [restrict_restrict, restrict_self]
  · intro J _ hJ
    exfalso
    apply hJ
    apply Subtype.ext
    exact Finset.mem_singleton.mp (Finpartition.parts_top_subset s J.2)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- An indicator tensor supported on a single coordinate tuple has `{P}`-rank at most `1` for
every partition `P` of a nonempty coordinate set. -/
theorem hasPartRankOne_indicator [CommMonoidWithZero F] [∀ j, DecidableEq (X j)]
    {s : Finset ι} (hs : s.Nonempty) (P : Finpartition s) (y : ∀ j : s, X j) (c : F) :
    HasPartRankOne P (fun x => if x = y then c else 0) := by
  have h1 : HasPartRankOne P (fun x => if x = y then (1 : F) else 0) := by
    rw [hasPartRankOne_def]
    refine ⟨fun J z => if z = restrict (P.subset J.2) y then 1 else 0, fun x => ?_⟩
    by_cases hxy : x = y
    · subst hxy
      simp
    · rw [ite_eq_right_iff.mpr fun h => absurd h hxy]
      have hne : ∃ j : s, x j ≠ y j := by
        by_contra hall
        push Not at hall
        exact hxy (funext hall)
      rcases hne with ⟨j, hj⟩
      rcases P.exists_mem j.2 with ⟨J, hJ, hjJ⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨J, hJ⟩ : P.parts)) ?_
      have hres : restrict (P.subset hJ) x ≠ restrict (P.subset hJ) y := by
        intro heq
        have hval := congrFun heq ⟨j.1, hjJ⟩
        rw [restrict_apply, restrict_apply] at hval
        exact hj hval
      simp [hres]
  have hsmul := hasPartRankOne_smul hs c h1
  convert hsmul using 1
  funext x
  change (if x = y then c else 0) = c * (if x = y then 1 else 0)
  split_ifs <;> simp

/-- The zero tensor has `R`-rank at most `1` for any nonempty family `R` on a nonempty set. -/
theorem hasRRankOne_zero [CommMonoidWithZero F] {s : Finset ι} (hs : s.Nonempty)
    {R : Finset (Finpartition s)} (hR : R.Nonempty) :
    HasRRankOne R (0 : Tensor X F s) := by
  rcases hR with ⟨P, hP⟩
  exact (hasRRankOne_def R 0).mpr ⟨P, hP, hasPartRankOne_zero hs P⟩

/-- Scaling preserves `R`-rank at most `1` on a nonempty coordinate set. -/
theorem hasRRankOne_smul [CommMonoid F] {s : Finset ι} (hs : s.Nonempty)
    {R : Finset (Finpartition s)} {T : Tensor X F s} (c : F) (hT : HasRRankOne R T) :
    HasRRankOne R (c • T) := by
  rw [hasRRankOne_def] at hT ⊢
  rcases hT with ⟨P, hP, hPT⟩
  exact ⟨P, hP, hasPartRankOne_smul hs c hPT⟩

/-- If `R₂` refines `R₁`, then every tensor of `R₂`-rank at most `1` has `R₁`-rank at most `1`. -/
theorem hasRRankOne_mono [CommMonoid F] {s : Finset ι} {R₂ R₁ : Finset (Finpartition s)}
    (hRef : FamilyRefines R₂ R₁) {T : Tensor X F s} (hT : HasRRankOne R₂ T) :
    HasRRankOne R₁ T := by
  rw [hasRRankOne_def] at hT ⊢
  rw [familyRefines_def] at hRef
  rcases hT with ⟨P₂, hP₂, hP₂T⟩
  rcases hRef P₂ hP₂ with ⟨P₁, hP₁, hle⟩
  exact ⟨P₁, hP₁, hasPartRankOne_of_le hle hP₂T⟩

/-- A tensor has `R`-rank at most `0` if and only if it is the zero tensor. -/
theorem hasRRankLe_zero_iff [CommSemiring F] {s : Finset ι}
    (R : Finset (Finpartition s)) (T : Tensor X F s) :
    HasRRankLe R 0 T ↔ T = 0 := by
  rw [hasRRankLe_def]
  constructor
  · rintro ⟨f, _, rfl⟩
    simp
  · rintro rfl
    exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩

/-- A tensor of `R`-rank at most `1` satisfies `HasRRankLe R 1`. -/
theorem hasRRankLe_of_one [CommSemiring F] {s : Finset ι} {R : Finset (Finpartition s)}
    {T : Tensor X F s} (hT : HasRRankOne R T) : HasRRankLe R 1 T := by
  rw [hasRRankLe_def]
  exact ⟨fun _ => T, fun _ => hT, by simp⟩

/-- Monotonicity of `HasRRankLe` in the rank bound by padding with zero tensors. -/
theorem hasRRankLe_mono_rank [CommSemiring F] {s : Finset ι} (hs : s.Nonempty)
    {R : Finset (Finpartition s)} (hR : R.Nonempty) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {T : Tensor X F s} (hT : HasRRankLe R k₁ T) : HasRRankLe R k₂ T := by
  rw [hasRRankLe_def] at hT ⊢
  rcases hT with ⟨f, hf, rfl⟩
  refine ⟨fun i : Fin k₂ => if h : i.1 < k₁ then f ⟨i.1, h⟩ else 0, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact hf ⟨i.1, h⟩
    · exact hasRRankOne_zero hs hR
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Fin.sum_univ_add]
    have h1 : (∑ i : Fin k₁,
        if h : (Fin.castAdd d i).1 < k₁ then f ⟨(Fin.castAdd d i).1, h⟩ else 0) =
        ∑ i : Fin k₁, f i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.2]
    have h2 : (∑ i : Fin d,
        if h : (Fin.natAdd k₁ i).1 < k₁ then f ⟨(Fin.natAdd k₁ i).1, h⟩ else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬ (k₁ + i.1 < k₁) := by omega
      simp [hnot]
    rw [h1, h2, add_zero]

/-- Subadditivity of `HasRRankLe` under tensor addition. -/
theorem hasRRankLe_add [CommSemiring F] {s : Finset ι} {R : Finset (Finpartition s)}
    {k₁ k₂ : ℕ} {T₁ T₂ : Tensor X F s}
    (h₁ : HasRRankLe R k₁ T₁) (h₂ : HasRRankLe R k₂ T₂) :
    HasRRankLe R (k₁ + k₂) (T₁ + T₂) := by
  rw [hasRRankLe_def] at h₁ h₂ ⊢
  rcases h₁ with ⟨f₁, hf₁, rfl⟩
  rcases h₂ with ⟨f₂, hf₂, rfl⟩
  refine ⟨Fin.append f₁ f₂, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · simpa using hf₁ i₁
    · simpa using hf₂ i₂
  · rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]

/-- Scaling preserves `HasRRankLe` on a nonempty coordinate set. -/
theorem hasRRankLe_smul [CommSemiring F] {s : Finset ι} (hs : s.Nonempty)
    {R : Finset (Finpartition s)} {k : ℕ} {T : Tensor X F s} (c : F)
    (hT : HasRRankLe R k T) : HasRRankLe R k (c • T) := by
  rw [hasRRankLe_def] at hT ⊢
  rcases hT with ⟨f, hf, rfl⟩
  exact ⟨fun i => c • f i, fun i => hasRRankOne_smul hs c (hf i), by rw [Finset.smul_sum]⟩

/-- A finite sum of tensors each of `R`-rank at most `1` has `R`-rank at most the number of
summands. -/
theorem hasRRankLe_sum [CommSemiring F] {s : Finset ι} {R : Finset (Finpartition s)}
    {κ : Type*} (u : Finset κ) (g : κ → Tensor X F s)
    (hg : ∀ i ∈ u, HasRRankOne R (g i)) :
    HasRRankLe R u.card (∑ i ∈ u, g i) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simpa using (hasRRankLe_zero_iff R (0 : Tensor X F s)).mpr rfl
  | insert a t ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, add_comm]
    refine hasRRankLe_add (hasRRankLe_of_one (hg a (Finset.mem_insert_self a t))) ?_
    exact ih fun i hi => hg i (Finset.mem_insert_of_mem hi)

/-- Monotonicity of `HasRRankLe` under refinement of partition families. -/
theorem hasRRankLe_mono_family [CommSemiring F] {s : Finset ι}
    {R₂ R₁ : Finset (Finpartition s)} (hRef : FamilyRefines R₂ R₁) {k : ℕ}
    {T : Tensor X F s} (hT : HasRRankLe R₂ k T) : HasRRankLe R₁ k T := by
  rw [hasRRankLe_def] at hT ⊢
  rcases hT with ⟨f, hf, rfl⟩
  exact ⟨f, fun i => hasRRankOne_mono hRef (hf i), rfl⟩

/-- Every tensor on a finite nonempty coordinate domain has finite `R`-rank for any nonempty
partition family `R`. -/
theorem exists_hasRRankLe [CommSemiring F] [∀ j, Finite (X j)] {s : Finset ι}
    (hs : s.Nonempty) {R : Finset (Finpartition s)} (hR : R.Nonempty)
    (T : Tensor X F s) : ∃ k, HasRRankLe R k T := by
  classical
  have : ∀ j, Fintype (X j) := fun j => Fintype.ofFinite (X j)
  rcases hR with ⟨P, hP⟩
  refine ⟨(Finset.univ : Finset (∀ j : s, X j)).card, ?_⟩
  have hsum : T = ∑ y : ∀ j : s, X j, fun x => if x = y then T y else 0 := by
    funext x
    simp
  rw [hsum]
  refine hasRRankLe_sum Finset.univ (fun y x => if x = y then T y else 0) fun y _ => ?_
  exact (hasRRankOne_def R _).mpr ⟨P, hP, hasPartRankOne_indicator hs P y (T y)⟩

/-- Upper bound on `rRank` from an explicit decomposition witness. -/
theorem rRank_le_of_hasRRankLe [CommSemiring F] {s : Finset ι}
    {R : Finset (Finpartition s)} {k : ℕ} {T : Tensor X F s}
    (hT : HasRRankLe R k T) : rRank R T ≤ k := by
  rw [rRank_def]
  exact Nat.sInf_le hT

/-- Every tensor on a finite nonempty coordinate domain admits an `R`-rank decomposition of
length `rRank R T`. -/
theorem hasRRankLe_rRank [CommSemiring F] [∀ j, Finite (X j)] {s : Finset ι}
    (hs : s.Nonempty) {R : Finset (Finpartition s)} (hR : R.Nonempty)
    (T : Tensor X F s) : HasRRankLe R (rRank R T) T := by
  rw [rRank_def]
  rcases exists_hasRRankLe hs hR T with ⟨k, hk⟩
  exact Nat.sInf_mem (s := {k : ℕ | HasRRankLe R k T}) ⟨k, hk⟩

/-- Characterization of `rRank R T ≤ k` via `HasRRankLe R k T`. -/
theorem rRank_le_iff [CommSemiring F] [∀ j, Finite (X j)] {s : Finset ι}
    (hs : s.Nonempty) {R : Finset (Finpartition s)} (hR : R.Nonempty)
    {k : ℕ} {T : Tensor X F s} :
    rRank R T ≤ k ↔ HasRRankLe R k T :=
  ⟨fun h => hasRRankLe_mono_rank hs hR h (hasRRankLe_rRank hs hR T),
    rRank_le_of_hasRRankLe⟩

/-- The zero tensor has `R`-rank equal to `0`. -/
@[simp]
theorem rRank_zero [CommSemiring F] {s : Finset ι} (R : Finset (Finpartition s)) :
    rRank R (0 : Tensor X F s) = 0 :=
  Nat.eq_zero_of_le_zero (rRank_le_of_hasRRankLe ((hasRRankLe_zero_iff R 0).mpr rfl))

/-- A tensor has `R`-rank `0` if and only if it is the zero tensor. -/
theorem rRank_eq_zero_iff [CommSemiring F] [∀ j, Finite (X j)] {s : Finset ι}
    (hs : s.Nonempty) {R : Finset (Finpartition s)} (hR : R.Nonempty)
    (T : Tensor X F s) : rRank R T = 0 ↔ T = 0 := by
  constructor
  · intro h
    have h0 := hasRRankLe_rRank hs hR T
    rw [h] at h0
    exact (hasRRankLe_zero_iff R T).mp h0
  · rintro rfl
    exact rRank_zero R

/-- Subadditivity of `rRank` under tensor addition. -/
theorem rRank_add_le [CommSemiring F] [∀ j, Finite (X j)] {s : Finset ι}
    (hs : s.Nonempty) {R : Finset (Finpartition s)} (hR : R.Nonempty)
    (T₁ T₂ : Tensor X F s) :
    rRank R (T₁ + T₂) ≤ rRank R T₁ + rRank R T₂ :=
  rRank_le_of_hasRRankLe
    (hasRRankLe_add (hasRRankLe_rRank hs hR T₁) (hasRRankLe_rRank hs hR T₂))

/-- Scalar multiplication does not increase `rRank`. -/
theorem rRank_smul_le [CommSemiring F] [∀ j, Finite (X j)] {s : Finset ι}
    (hs : s.Nonempty) {R : Finset (Finpartition s)} (hR : R.Nonempty)
    (c : F) (T : Tensor X F s) :
    rRank R (c • T) ≤ rRank R T :=
  rRank_le_of_hasRRankLe (hasRRankLe_smul hs c (hasRRankLe_rRank hs hR T))

/-- Subadditivity of `rRank` under tensor subtraction over a commutative ring. -/
theorem rRank_sub_le [CommRing F] [∀ j, Finite (X j)] {s : Finset ι}
    (hs : s.Nonempty) {R : Finset (Finpartition s)} (hR : R.Nonempty)
    (T₁ T₂ : Tensor X F s) :
    rRank R (T₁ - T₂) ≤ rRank R T₁ + rRank R T₂ := by
  have hsub : T₁ - T₂ = T₁ + (-1 : F) • T₂ := by
    funext x
    simp [sub_eq_add_neg]
  rw [hsub]
  exact (rRank_add_le hs hR T₁ ((-1 : F) • T₂)).trans
    (Nat.add_le_add_left (rRank_smul_le hs hR (-1 : F) T₂) _)

/-- A tensor of `R`-rank at most `1` has `rRank` at most `1`. -/
theorem rRank_le_one_of_hasRRankOne [CommSemiring F] {s : Finset ι}
    {R : Finset (Finpartition s)} {T : Tensor X F s} (hT : HasRRankOne R T) :
    rRank R T ≤ 1 :=
  rRank_le_of_hasRRankLe (hasRRankLe_of_one hT)

/-- If the trivial partition `⊤` belongs to `R`, every tensor has `R`-rank at most `1`. -/
theorem rRank_le_one_of_top_mem [CommSemiring F] {s : Finset ι} (hs : s.Nonempty)
    {R : Finset (Finpartition s)} (hTop : (⊤ : Finpartition s) ∈ R)
    (T : Tensor X F s) : rRank R T ≤ 1 :=
  rRank_le_one_of_hasRRankOne ((hasRRankOne_def R T).mpr ⟨⊤, hTop, hasPartRankOne_top hs T⟩)

/-- If the trivial partition `⊤` belongs to `R` and `T ≠ 0`, then `T` has `R`-rank `1`. -/
theorem rRank_eq_one_of_top_mem [CommSemiring F] {s : Finset ι} (hs : s.Nonempty)
    {R : Finset (Finpartition s)} (hTop : (⊤ : Finpartition s) ∈ R)
    {T : Tensor X F s} (hT : T ≠ 0) : rRank R T = 1 := by
  have hle : rRank R T ≤ 1 := rRank_le_one_of_top_mem hs hTop T
  have hne : rRank R T ≠ 0 := by
    intro h0
    have h1 : HasRRankLe R 1 T :=
      hasRRankLe_of_one ((hasRRankOne_def R T).mpr ⟨⊤, hTop, hasPartRankOne_top hs T⟩)
    have hmem : HasRRankLe R (rRank R T) T := by
      rw [rRank_def]
      exact Nat.sInf_mem (s := {k : ℕ | HasRRankLe R k T}) ⟨1, h1⟩
    rw [h0] at hmem
    exact hT ((hasRRankLe_zero_iff R T).mp hmem)
  omega

/-- If the trivial partition `⊤` belongs to `R`, a tensor has `R`-rank `0` if it is zero and
`1` otherwise. -/
theorem rRank_of_top_mem [CommSemiring F] {s : Finset ι} (hs : s.Nonempty)
    {R : Finset (Finpartition s)} (hTop : (⊤ : Finpartition s) ∈ R)
    (T : Tensor X F s) [Decidable (T = 0)] : rRank R T = if T = 0 then 0 else 1 := by
  split_ifs with hT
  · subst hT; exact rRank_zero R
  · exact rRank_eq_one_of_top_mem hs hTop hT

/-- Every order-`1` tensor has `R`-rank `0` if it is zero and `1` otherwise, for any nonempty
partition family `R`. -/
theorem rRank_of_card_eq_one [CommSemiring F] {s : Finset ι} (hs1 : s.card = 1)
    {R : Finset (Finpartition s)} (hR : R.Nonempty) (T : Tensor X F s) [Decidable (T = 0)] :
    rRank R T = if T = 0 then 0 else 1 := by
  have hs : s.Nonempty := Finset.card_pos.mp (by omega)
  rcases hR with ⟨P, hP⟩
  have hPtop : P = ⊤ := by
    apply Finpartition.ext
    rw [parts_top_of_nonempty hs]
    ext K
    rw [Finset.mem_singleton]
    constructor
    · intro hK
      have hKne : K.Nonempty := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hK)
      have hKsub : K ⊆ s := P.subset hK
      exact Finset.eq_of_subset_of_card_le hKsub (by have := hKne.card_pos; omega)
    · intro hKs
      rw [hKs]
      rcases P.parts_nonempty hs.ne_empty with ⟨J, hJ⟩
      have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hJ)
      have hJeq : J = s :=
        Finset.eq_of_subset_of_card_le (P.subset hJ) (by have := hJne.card_pos; omega)
      exact hJeq ▸ hJ
  rw [hPtop] at hP
  exact rRank_of_top_mem hs hP T

end

end PartAndRRankBasics

section FamilyOrderAndDiagonal

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} {F : Type*}

private theorem extendBipartition_top_top_mem_R_pr {s A : Finset ι} (hA : A ⊆ s)
    (hAne : A.Nonempty) (hAne' : (s \ A).Nonempty) :
    extendBipartition hA (⊤ : Finpartition (s \ A)) (⊤ : Finpartition A) ∈ R_pr s := by
  rw [mem_R_pr, parts_extendBipartition, parts_top_of_nonempty hAne', parts_top_of_nonempty hAne]
  have hne : s \ A ≠ A := by
    intro h
    rcases hAne with ⟨x, hx⟩
    have : x ∈ s \ A := h.symm ▸ hx
    exact (Finset.mem_sdiff.mp this).2 hx
  rw [Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem]
  · simp
  · simpa using hne.symm

public section

/-- Refinements of partition families do not decrease the `R`-rank of any tensor. -/
theorem refinements_do_not_decrease_rank [CommSemiring F] [∀ j, Finite (X j)]
    {s : Finset ι} (hs : s.Nonempty) {R₁ R₂ : Finset (Finpartition s)}
    (hR₂ : R₂.Nonempty) (hRef : FamilyRefines R₂ R₁) (T : Tensor X F s) :
    rRank R₁ T ≤ rRank R₂ T :=
  rRank_le_of_hasRRankLe (hasRRankLe_mono_family hRef (hasRRankLe_rRank hs hR₂ T))

/-- The discrete partition family `R_tr s` refines every nonempty partition family. -/
theorem familyRefines_R_tr {s : Finset ι} {R : Finset (Finpartition s)} (hR : R.Nonempty) :
    FamilyRefines (R_tr s) R := by
  rw [familyRefines_def]
  intro P₂ hP₂
  rw [mem_R_tr] at hP₂
  subst hP₂
  rcases hR with ⟨P₁, hP₁⟩
  exact ⟨P₁, hP₁, bot_le⟩

/-- Every partition family refines the trivial singleton family `{⊤}`. -/
theorem familyRefines_top {s : Finset ι} (R : Finset (Finpartition s)) :
    FamilyRefines R {⊤} := by
  rw [familyRefines_def]
  intro P _
  exact ⟨⊤, Finset.mem_singleton_self ⊤, le_top⟩

/-- Every partition family on a set of cardinality at least `2` that excludes `⊤` refines
the bipartition family `R_pr s`. -/
theorem familyRefines_R_pr {s : Finset ι} (hs : 2 ≤ s.card)
    {R : Finset (Finpartition s)} (hTop : (⊤ : Finpartition s) ∉ R) :
    FamilyRefines R (R_pr s) := by
  have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
  rw [familyRefines_def]
  intro P hP
  have hPne : P ≠ ⊤ := fun h => hTop (h ▸ hP)
  rcases P.parts_nonempty hsne.ne_empty with ⟨J, hJ⟩
  have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hJ)
  have hJsub : J ⊆ s := P.subset hJ
  have hJnes : J ≠ s := by
    intro hJs
    apply hPne
    apply Finpartition.ext
    rw [parts_top_of_nonempty hsne]
    ext K
    rw [Finset.mem_singleton]
    constructor
    · intro hK
      by_contra hKns
      have hdisj : Disjoint K J := P.disjoint hK hJ (hJs.symm ▸ hKns)
      have hKsub : K ⊆ J := hJs.symm ▸ P.subset hK
      have hKempty : K = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj ▸
        (Finset.inter_eq_left.mpr hKsub).symm
      exact P.ne_bot hK hKempty
    · rintro rfl
      exact hJs ▸ hJ
  have hsJne : (s \ J).Nonempty := Finset.sdiff_nonempty.mpr fun h => hJnes (hJsub.antisymm h)
  let B : Finpartition s := extendBipartition hJsub ⊤ ⊤
  refine ⟨B, extendBipartition_top_top_mem_R_pr hJsub hJne hsJne, ?_⟩
  intro K hK
  by_cases hKJ : K = J
  · refine ⟨J, ?_, hKJ.subset⟩
    rw [mem_parts_extendBipartition, parts_top_of_nonempty hJne]
    exact Or.inr (Finset.mem_singleton_self J)
  · refine ⟨s \ J, ?_, ?_⟩
    · rw [mem_parts_extendBipartition, parts_top_of_nonempty hsJne]
      exact Or.inl (Finset.mem_singleton_self (s \ J))
    · exact Finset.subset_sdiff.mpr ⟨P.subset hK, P.disjoint hK hJ hKJ⟩

/-- Whenever `2 ≤ |s|` and `R` is a nonempty family of partitions of `s` not containing the
trivial partition `⊤`, the partition rank of any tensor `T` is at most its `R`-rank
(`arXiv:2310.11356`, Section 1.2). -/
theorem partitionRank_le_rRank_of_top_notMem [CommSemiring F] [∀ j, Finite (X j)]
    {s : Finset ι} (hs : 2 ≤ s.card) {R : Finset (Finpartition s)}
    (hR : R.Nonempty) (hTop : (⊤ : Finpartition s) ∉ R) (T : Tensor X F s) :
    partitionRank T ≤ rRank R T := by
  rw [partitionRank_def]
  exact refinements_do_not_decrease_rank (Finset.card_pos.mp (by omega)) hR
    (familyRefines_R_pr hs hTop) T

/-- The least common refinement `familyInf R₁ R₂` refines `R₁`. -/
theorem familyInf_refines_left {s : Finset ι} (R₁ R₂ : Finset (Finpartition s)) :
    FamilyRefines (familyInf R₁ R₂) R₁ := by
  rw [familyRefines_def]
  intro P hP
  rcases mem_familyInf.mp hP with ⟨P₁, hP₁, P₂, _, rfl⟩
  exact ⟨P₁, hP₁, inf_le_left⟩

/-- The least common refinement `familyInf R₁ R₂` refines `R₂`. -/
theorem familyInf_refines_right {s : Finset ι} (R₁ R₂ : Finset (Finpartition s)) :
    FamilyRefines (familyInf R₁ R₂) R₂ := by
  rw [familyRefines_def]
  intro P hP
  rcases mem_familyInf.mp hP with ⟨P₁, _, P₂, hP₂, rfl⟩
  exact ⟨P₂, hP₂, inf_le_right⟩

/-- Monotonicity of `familyInf` in both arguments with respect to `FamilyRefines`. -/
theorem familyInf_mono {s : Finset ι} {R₁' R₁ R₂' R₂ : Finset (Finpartition s)}
    (h₁ : FamilyRefines R₁' R₁) (h₂ : FamilyRefines R₂' R₂) :
    FamilyRefines (familyInf R₁' R₂') (familyInf R₁ R₂) := by
  rw [familyRefines_def] at h₁ h₂ ⊢
  intro P hP
  rcases mem_familyInf.mp hP with ⟨P₁', hP₁', P₂', hP₂', rfl⟩
  rcases h₁ P₁' hP₁' with ⟨P₁, hP₁, hle₁⟩
  rcases h₂ P₂' hP₂' with ⟨P₂, hP₂, hle₂⟩
  exact ⟨P₁ ⊓ P₂, mem_familyInf.mpr ⟨P₁, hP₁, P₂, hP₂, rfl⟩, inf_le_inf hle₁ hle₂⟩

/-- The diagonal tensor `deltaPart F P` is nonzero over a nontrivial coefficient ring and
nonempty index alphabet. -/
theorem deltaPart_ne_zero [CommMonoidWithZero F] [Nontrivial F] {α : Type*}
    [DecidableEq α] [Nonempty α] {s : Finset ι} (P : Finpartition s) :
    deltaPart F (α := α) P ≠ 0 := by
  intro h0
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hx := congrFun h0 (fun _ => a₀)
  simp only [deltaPart_apply, deltaSet_apply, restrict_apply, Pi.zero_apply] at hx
  simp at hx

/-- The diagonal tensor `deltaPart F P` has `{P}`-rank at most `1`. -/
theorem hasPartRankOne_deltaPart [CommMonoidWithZero F] {α : Type*} [DecidableEq α]
    {s : Finset ι} (P : Finpartition s) :
    HasPartRankOne P (deltaPart F (α := α) P) := by
  rw [hasPartRankOne_def]
  exact ⟨fun J => deltaSet F J.1, fun x => deltaPart_apply F P x⟩

/-- If `P` refines some partition `P₀ ∈ R`, then the diagonal tensor `deltaPart F P` has
`R`-rank equal to `1`. -/
theorem rRank_deltaPart_eq_one_of_le [CommSemiring F] [Nontrivial F] {α : Type*}
    [DecidableEq α] [Nonempty α] {s : Finset ι}
    {R : Finset (Finpartition s)} {P P₀ : Finpartition s} (hP₀ : P₀ ∈ R) (hle : P ≤ P₀) :
    rRank R (deltaPart F (α := α) P) = 1 := by
  have hone : HasRRankOne R (deltaPart F (α := α) P) :=
    (hasRRankOne_def R _).mpr ⟨P₀, hP₀, hasPartRankOne_of_le hle (hasPartRankOne_deltaPart P)⟩
  have hle1 : rRank R (deltaPart F (α := α) P) ≤ 1 := rRank_le_one_of_hasRRankOne hone
  have hne0 : rRank R (deltaPart F (α := α) P) ≠ 0 := by
    intro h0
    have hmem : HasRRankLe R (rRank R (deltaPart F (α := α) P)) (deltaPart F (α := α) P) := by
      rw [rRank_def]
      exact Nat.sInf_mem (s := {k : ℕ | HasRRankLe R k (deltaPart F (α := α) P)})
        ⟨1, hasRRankLe_of_one hone⟩
    rw [h0] at hmem
    exact deltaPart_ne_zero P ((hasRRankLe_zero_iff R _).mp hmem)
  omega

/-- Removing a part `J ∈ Q.parts` via `Q.avoid J` simply erases `J` from `Q.parts`. -/
theorem parts_avoid_of_mem {s J : Finset ι} {Q : Finpartition s} (hJ : J ∈ Q.parts) :
    (Q.avoid J).parts = Q.parts.erase J := by
  ext K
  rw [Finpartition.mem_avoid, Finset.mem_erase]
  constructor
  · rintro ⟨L, hL, hnotle, rfl⟩
    have hLJ : L ≠ J := fun heq => hnotle (heq.le)
    have hdisj : Disjoint L J := Q.disjoint hL hJ hLJ
    rw [hdisj.sdiff_eq_left]
    exact ⟨hLJ, hL⟩
  · rintro ⟨hKJ, hK⟩
    refine ⟨K, hK, ?_, (Q.disjoint hK hJ hKJ).sdiff_eq_left⟩
    intro hle
    have hdisj : Disjoint K J := Q.disjoint hK hJ hKJ
    exact Q.ne_bot hK ((Finset.inter_eq_left.mpr hle).symm.trans
      (Finset.disjoint_iff_inter_eq_empty.mp hdisj))

/-- Factoring `deltaPart F P` along a part `J ∈ P.parts` as a `mulSplit` product. -/
theorem deltaPart_eq_mulSplit [CommMonoidWithZero F] {α : Type*} [DecidableEq α]
    {s J : Finset ι} {P : Finpartition s} (hJ : J ∈ P.parts) :
    deltaPart F (α := α) P =
      mulSplit (P.subset hJ) (deltaPart F (P.avoid J)) (deltaSet F J) := by
  funext x
  rw [deltaPart_apply, mulSplit_apply, deltaPart_apply]
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ (⟨J, hJ⟩ : P.parts))]
  congr 1
  have hav : (P.avoid J).parts = P.parts.erase J := parts_avoid_of_mem hJ
  refine Finset.prod_bij (fun K hK => (⟨K.1, hav ▸ Finset.mem_erase.mpr
      ⟨fun h => (Finset.mem_erase.mp hK).1 (Subtype.ext h), K.2⟩⟩ : (P.avoid J).parts))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro K₁ _ K₂ _ h
    exact Subtype.ext (congrArg (Subtype.val : (P.avoid J).parts → Finset ι) h)
  · intro K _
    have hK' : K.1 ∈ P.parts.erase J := hav ▸ K.2
    refine ⟨⟨K.1, (Finset.mem_erase.mp hK').2⟩, ?_, Subtype.ext rfl⟩
    exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hK').1 (congrArg Subtype.val h),
      Finset.mem_univ _⟩
  · intro K _
    simp only [restrict_restrict]

end

end FamilyOrderAndDiagonal

section AuxiliaryFamiliesAndSplitting

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} {F : Type*}

private theorem reduce_mulSplit_linearIndependent [Field F] {s J : Finset ι} (hJ : J ⊆ s)
    {R' : Finset (Finpartition (s \ J))} :
    ∀ {r₀ : ℕ} (A₀ : Fin r₀ → Tensor X F (s \ J)) (B₀ : Fin r₀ → Tensor X F J),
      (∀ i, HasRRankOne R' (A₀ i)) →
      ∃ (r : ℕ) (A : Fin r → Tensor X F (s \ J)) (B : Fin r → Tensor X F J),
        r ≤ r₀ ∧
        LinearIndependent F A ∧
        (∀ i, HasRRankOne R' (A i)) ∧
        ∑ i, mulSplit hJ (A₀ i) (B₀ i) = ∑ i, mulSplit hJ (A i) (B i) := by
  intro r₀
  induction r₀ with
  | zero =>
    intro A₀ B₀ hA₀
    exact ⟨0, A₀, B₀, le_rfl, linearIndependent_empty_type, hA₀, rfl⟩
  | succ n ih =>
    intro A₀ B₀ hA₀
    by_cases hli : LinearIndependent F A₀
    · exact ⟨n + 1, A₀, B₀, le_rfl, hli, hA₀, rfl⟩
    · rw [Fintype.not_linearIndependent_iff] at hli
      rcases hli with ⟨c, hsum, i₀, hc₀⟩
      have hAi₀ : A₀ i₀ =
          ∑ j : Fin n, (-(c i₀)⁻¹ * c (i₀.succAbove j)) • A₀ (i₀.succAbove j) := by
        have hsplit : c i₀ • A₀ i₀ + ∑ j : Fin n, c (i₀.succAbove j) • A₀ (i₀.succAbove j) = 0 := by
          rwa [← Fin.sum_univ_succAbove (fun i => c i • A₀ i) i₀]
        have h1 : c i₀ • A₀ i₀ = -(∑ j : Fin n, c (i₀.succAbove j) • A₀ (i₀.succAbove j)) :=
          eq_neg_of_add_eq_zero_left hsplit
        have h2 := congrArg ((c i₀)⁻¹ • ·) h1
        rw [smul_smul, inv_mul_cancel₀ hc₀, one_smul, smul_neg, ← neg_smul, Finset.smul_sum] at h2
        rw [h2]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul]
      let A₁ : Fin n → Tensor X F (s \ J) := fun j => A₀ (i₀.succAbove j)
      let B₁ : Fin n → Tensor X F J :=
        fun j => B₀ (i₀.succAbove j) + (-(c i₀)⁻¹ * c (i₀.succAbove j)) • B₀ i₀
      have hsum_eq : ∑ i, mulSplit hJ (A₀ i) (B₀ i) = ∑ j, mulSplit hJ (A₁ j) (B₁ j) := by
        funext x
        rw [Finset.sum_apply, Finset.sum_apply,
          Fin.sum_univ_succAbove (fun i => mulSplit hJ (A₀ i) (B₀ i) x) i₀]
        simp only [mulSplit_apply, A₁, B₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hAi₀, Finset.sum_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rcases ih A₁ B₁ (fun j => hA₀ (i₀.succAbove j)) with ⟨r, A, B, hrn, hli', hA', hEq⟩
      exact ⟨r, A, B, hrn.trans (Nat.le_succ n), hli', hA', hsum_eq.trans hEq⟩

public section

/-- The `mulSplit` product of a `{Q'}`-rank-`1` tensor on `s \ J` and a `{B}`-rank-`1` tensor
on `J` has `{extendBipartition hJ Q' B}`-rank at most `1`. -/
theorem hasPartRankOne_extendBipartition [CommMonoid F] {s J : Finset ι} (hJ : J ⊆ s)
    {Q' : Finpartition (s \ J)} {B : Finpartition J}
    {A : Tensor X F (s \ J)} {C : Tensor X F J}
    (hA : HasPartRankOne Q' A) (hC : HasPartRankOne B C) :
    HasPartRankOne (extendBipartition hJ Q' B) (mulSplit hJ A C) := by
  rw [hasPartRankOne_def] at hA hC ⊢
  rcases hA with ⟨a, ha⟩
  rcases hC with ⟨b, hb⟩
  have hdisj : Disjoint Q'.parts B.parts := by
    rw [Finset.disjoint_left]
    intro K hKQ hKB
    have hKne : K.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Q'.ne_bot hKQ)
    rcases hKne with ⟨x, hx⟩
    exact (Finset.mem_sdiff.mp (Q'.subset hKQ hx)).2 (B.subset hKB hx)
  refine ⟨fun K z =>
      if hK : K.1 ∈ Q'.parts then a ⟨K.1, hK⟩ z
      else b ⟨K.1, ((mem_parts_extendBipartition hJ Q' B).mp K.2).resolve_left hK⟩ z, fun x => ?_⟩
  rw [mulSplit_apply, ha, hb]
  let E := extendBipartition hJ Q' B
  have hE : E.parts = Q'.parts ∪ B.parts := parts_extendBipartition hJ Q' B
  have hsplit :
      (∏ K : E.parts,
        if hK : K.1 ∈ Q'.parts then a ⟨K.1, hK⟩ (restrict (E.subset K.2) x)
        else b ⟨K.1, ((mem_parts_extendBipartition hJ Q' B).mp K.2).resolve_left hK⟩
          (restrict (E.subset K.2) x)) =
      (∏ K : E.parts,
        if hK : K.1 ∈ Q'.parts then a ⟨K.1, hK⟩ (restrict (E.subset K.2) x) else 1) *
      (∏ K : E.parts,
        if hK : K.1 ∈ Q'.parts then 1
        else b ⟨K.1, ((mem_parts_extendBipartition hJ Q' B).mp K.2).resolve_left hK⟩
          (restrict (E.subset K.2) x)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun K _ => ?_
    split_ifs <;> simp
  change _ = ∏ K : E.parts, _
  rw [hsplit]
  congr 1
  · refine Finset.prod_bij_ne_one
      (fun (K : Q'.parts) _ _ => (⟨K.1, hE ▸ Finset.mem_union_left _ K.2⟩ : E.parts))
      (fun _ _ _ => Finset.mem_univ _)
      (fun _ _ _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : E.parts → Finset ι) h))
      ?_ ?_
    · intro K _ hne
      have hKQ : K.1 ∈ Q'.parts := by
        by_contra hnot
        exact hne (by simp [hnot])
      exact ⟨⟨K.1, hKQ⟩, Finset.mem_univ _,
        fun h1 => hne (by simpa [hKQ, restrict_restrict] using h1),
        Subtype.ext rfl⟩
    · intro K _ _
      simp [K.2, restrict_restrict]
  · refine Finset.prod_bij_ne_one
      (fun (K : B.parts) _ _ => (⟨K.1, hE ▸ Finset.mem_union_right _ K.2⟩ : E.parts))
      (fun _ _ _ => Finset.mem_univ _)
      (fun _ _ _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : E.parts → Finset ι) h))
      ?_ ?_
    · intro K _ hne
      have hnotQ : K.1 ∉ Q'.parts := by
        intro hKQ
        exact hne (by simp [hKQ])
      have hKB : K.1 ∈ B.parts :=
        ((mem_parts_extendBipartition hJ Q' B).mp K.2).resolve_left hnotQ
      exact ⟨⟨K.1, hKB⟩, Finset.mem_univ _,
        fun h1 => hne (by simpa [hnotQ, restrict_restrict] using h1),
        Subtype.ext rfl⟩
    · intro K _ _
      have hnotQ : K.1 ∉ Q'.parts := Finset.disjoint_right.mp hdisj K.2
      simp [hnotQ, restrict_restrict]

/-- If `A` has `R_comp R J`-rank at most `1` and `C` has `R_pr J`-rank at most `1`, then
`mulSplit hJ A C` has `R_new R J hJ`-rank at most `1`. -/
theorem hasRRankOne_R_new_of_mulSplit [CommMonoid F] {s J : Finset ι} (hJ : J ⊆ s)
    {R : Finset (Finpartition s)} {A : Tensor X F (s \ J)} {C : Tensor X F J}
    (hA : HasRRankOne (R_comp R J) A) (hC : HasRRankOne (R_pr J) C) :
    HasRRankOne (R_new R J hJ) (mulSplit hJ A C) := by
  rw [hasRRankOne_def] at hA hC ⊢
  rcases hA with ⟨Q', hQ', hQ'A⟩
  rcases hC with ⟨B, hB, hBC⟩
  exact ⟨extendBipartition hJ Q' B, (mem_R_new hJ).mpr ⟨Q', hQ', B, hB, rfl⟩,
    hasPartRankOne_extendBipartition hJ hQ'A hBC⟩

/-- If `A` has `R_comp R J`-rank at most `1` and `C` has `R_pr J`-rank at most `1`, then
`mulSplit hJ A C` has `R_prime R J hJ`-rank at most `1`. -/
theorem hasRRankOne_R_prime_of_mulSplit [CommMonoid F] {s J : Finset ι} (hJ : J ⊆ s)
    {R : Finset (Finpartition s)} {A : Tensor X F (s \ J)} {C : Tensor X F J}
    (hA : HasRRankOne (R_comp R J) A) (hC : HasRRankOne (R_pr J) C) :
    HasRRankOne (R_prime R J hJ) (mulSplit hJ A C) :=
  hasRRankOne_mono (familyRefines_of_subset fun _ hP => (mem_R_prime hJ).mpr (Or.inr hP))
    (hasRRankOne_R_new_of_mulSplit hJ hA hC)

/-- If `A` has `familyInf (R_comp R₁ J) (R_comp R₂ J)`-rank at most `1` and `B` is any tensor
on a nonempty subset `J ⊆ s`, then `mulSplit hJ A B` has `familyInf R₁ R₂`-rank at most `1`. -/
theorem hasRRankOne_familyInf_of_mulSplit [CommMonoid F] {s J : Finset ι}
    (hJ : J ⊆ s) (hJne : J.Nonempty)
    {R₁ R₂ : Finset (Finpartition s)} {A : Tensor X F (s \ J)} (B : Tensor X F J)
    (hA : HasRRankOne (familyInf (R_comp R₁ J) (R_comp R₂ J)) A) :
    HasRRankOne (familyInf R₁ R₂) (mulSplit hJ A B) := by
  rw [hasRRankOne_def] at hA ⊢
  rcases hA with ⟨P', hP', hP'A⟩
  rcases mem_familyInf.mp hP' with ⟨Q₁', hQ₁', Q₂', hQ₂', rfl⟩
  rcases mem_R_comp.mp hQ₁' with ⟨Q₁, hQ₁, hJQ₁, rfl⟩
  rcases mem_R_comp.mp hQ₂' with ⟨Q₂, hQ₂, hJQ₂, rfl⟩
  have heq : extendBipartition hJ (Q₁.avoid J ⊓ Q₂.avoid J) ⊤ = Q₁ ⊓ Q₂ := by
    apply Finpartition.ext
    rw [parts_extendBipartition, parts_top_of_nonempty hJne]
    ext K
    simp only [Finset.mem_union, Finset.mem_singleton, Finpartition.parts_inf, Finset.mem_erase,
      Finset.mem_image, Finset.mem_product, Prod.exists,
      parts_avoid_of_mem hJQ₁, parts_avoid_of_mem hJQ₂]
    constructor
    · rintro (⟨hKne, K₁, K₂, ⟨⟨_, hK₁⟩, ⟨_, hK₂⟩⟩, rfl⟩ | hKJ)
      · exact ⟨hKne, K₁, K₂, ⟨hK₁, hK₂⟩, rfl⟩
      · rw [hKJ]
        exact ⟨hJne.ne_empty, J, J, ⟨hJQ₁, hJQ₂⟩, Finset.inter_self J⟩
    · rintro ⟨hKne, K₁, K₂, ⟨hK₁, hK₂⟩, rfl⟩
      by_cases h1 : K₁ = J
      · rw [h1] at hKne hK₁ ⊢
        by_cases h2 : K₂ = J
        · rw [h2]
          exact Or.inr (Finset.inter_self J)
        · exfalso
          exact hKne (Finset.disjoint_iff_inter_eq_empty.mp (Q₂.disjoint hJQ₂ hK₂ (Ne.symm h2)))
      · by_cases h2 : K₂ = J
        · rw [h2] at hKne hK₂ ⊢
          exfalso
          exact hKne (Finset.disjoint_iff_inter_eq_empty.mp (Q₁.disjoint hK₁ hJQ₁ h1))
        · exact Or.inl ⟨hKne, K₁, K₂, ⟨⟨h1, hK₁⟩, ⟨h2, hK₂⟩⟩, rfl⟩
  refine ⟨Q₁ ⊓ Q₂, mem_familyInf.mpr ⟨Q₁, hQ₁, Q₂, hQ₂, rfl⟩, ?_⟩
  rw [← heq]
  exact hasPartRankOne_extendBipartition hJ hP'A (hasPartRankOne_top hJne B)

/-- The fragmented family `R_prime R J hJ` refines `R`. -/
theorem familyRefines_R_prime {s J : Finset ι} (hJ : J ⊆ s) (R : Finset (Finpartition s)) :
    FamilyRefines (R_prime R J hJ) R := by
  rw [familyRefines_def]
  intro P hP
  rcases (mem_R_prime hJ).mp hP with hPm | hPn
  · exact ⟨P, (mem_R_minus.mp hPm).1, le_rfl⟩
  · rcases (mem_R_new hJ).mp hPn with ⟨Q', hQ', B, _, rfl⟩
    rcases mem_R_comp.mp hQ' with ⟨Q, hQ, hJQ, rfl⟩
    refine ⟨Q, hQ, ?_⟩
    intro K hK
    rcases (mem_parts_extendBipartition hJ (Q.avoid J) B).mp hK with hKq | hKb
    · rw [parts_avoid_of_mem hJQ] at hKq
      exact ⟨K, (Finset.mem_erase.mp hKq).2, Finset.Subset.rfl⟩
    · exact ⟨J, hJQ, B.subset hKb⟩

/-- Any set of cardinality at least `2` admits at least one bipartition. -/
theorem R_pr_nonempty {J : Finset ι} (hJ : 2 ≤ J.card) : (R_pr J).Nonempty := by
  have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
  rcases hJne with ⟨a, ha⟩
  have hsub : ({a} : Finset ι) ⊆ J := Finset.singleton_subset_iff.mpr ha
  have hsne : (J \ {a}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have hcard := Finset.card_sdiff_of_subset hsub
    rw [he, Finset.card_empty, Finset.card_singleton] at hcard
    omega
  exact ⟨extendBipartition hsub ⊤ ⊤,
    extendBipartition_top_top_mem_R_pr hsub (Finset.singleton_nonempty a) hsne⟩

/-- If `R` is nonempty and `J ⊆ s` has cardinality at least `2`, then `R_prime R J hJ` is
nonempty. -/
theorem R_prime_nonempty {s J : Finset ι} (hJ : J ⊆ s) (hJ2 : 2 ≤ J.card)
    {R : Finset (Finpartition s)} (hR : R.Nonempty) :
    (R_prime R J hJ).Nonempty := by
  rcases hR with ⟨Q, hQ⟩
  by_cases hJQ : J ∈ Q.parts
  · rcases R_pr_nonempty hJ2 with ⟨B, hB⟩
    refine ⟨extendBipartition hJ (Q.avoid J) B, (mem_R_prime hJ).mpr (Or.inr ?_)⟩
    exact (mem_R_new hJ).mpr ⟨Q.avoid J, mem_R_comp.mpr ⟨Q, hQ, hJQ, rfl⟩, B, hB, rfl⟩
  · exact ⟨Q, (mem_R_prime hJ).mpr (Or.inl (mem_R_minus.mpr ⟨hQ, hJQ⟩))⟩

/-- Every `R`-rank decomposition of length `k` splits along `J ⊆ s` into a linearly independent
`R_comp`-part and an `R_minus`-part of total length at most `k`. -/
theorem exists_split_decomp [Field F] {s J : Finset ι} (hJ : J ⊆ s)
    {R : Finset (Finpartition s)} {k : ℕ} {T : Tensor X F s}
    (hT : HasRRankLe R k T) :
    ∃ (r s' : ℕ) (A : Fin r → Tensor X F (s \ J)) (B : Fin r → Tensor X F J)
      (F_ : Fin s' → Tensor X F s),
      r + s' ≤ k ∧
      LinearIndependent F A ∧
      (∀ i, HasRRankOne (R_comp R J) (A i)) ∧
      (∀ i, HasRRankOne (R_minus R J) (F_ i)) ∧
      T = ∑ i, mulSplit hJ (A i) (B i) + ∑ i, F_ i := by
  classical
  rw [hasRRankLe_def] at hT
  rcases hT with ⟨f, hf, rfl⟩
  let Iplus : Finset (Fin k) := Finset.univ.filter fun i => HasRRankOne (R_plus R J) (f i)
  let Iminus : Finset (Fin k) := Finset.univ.filter fun i => ¬ HasRRankOne (R_plus R J) (f i)
  have hcard : Iplus.card + Iminus.card = k := by
    have := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun i => HasRRankOne (R_plus R J) (f i)) (f := fun _ => (1 : ℕ))
    simpa [Iplus, Iminus] using this
  have hsum_split : (∑ i : Fin k, f i) = (∑ i ∈ Iplus, f i) + (∑ i ∈ Iminus, f i) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun i => HasRRankOne (R_plus R J) (f i))]
  have hfactor : ∀ i ∈ Iplus,
      ∃ (A : Tensor X F (s \ J)) (B : Tensor X F J),
        HasRRankOne (R_comp R J) A ∧ f i = mulSplit hJ A B := by
    intro i hi
    have hpi : HasRRankOne (R_plus R J) (f i) := (Finset.mem_filter.mp hi).2
    rw [hasRRankOne_def] at hpi
    rcases hpi with ⟨P, hP, hPf⟩
    rcases mem_R_plus.mp hP with ⟨hPR, hJP⟩
    rw [hasPartRankOne_def] at hPf
    rcases hPf with ⟨a, ha⟩
    have hav : (P.avoid J).parts = P.parts.erase J := parts_avoid_of_mem hJP
    have hKmem : ∀ K : (P.avoid J).parts, K.1 ∈ P.parts := fun K => by
      have hKe : K.1 ∈ P.parts.erase J := by
        rw [← hav]
        exact K.2
      exact (Finset.mem_erase.mp hKe).2
    let a' : ∀ K : (P.avoid J).parts, Tensor X F K.1 := fun K => a ⟨K.1, hKmem K⟩
    let A : Tensor X F (s \ J) :=
      fun y => ∏ K : (P.avoid J).parts, a' K (restrict ((P.avoid J).subset K.2) y)
    let B : Tensor X F J := a ⟨J, hJP⟩
    refine ⟨A, B, ?_, ?_⟩
    · exact (hasRRankOne_def (R_comp R J) A).mpr
        ⟨P.avoid J, mem_R_comp.mpr ⟨P, hPR, hJP, rfl⟩,
          (hasPartRankOne_def (P.avoid J) A).mpr ⟨a', fun _ => rfl⟩⟩
    · funext x
      rw [ha x, mulSplit_apply]
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ (⟨J, hJP⟩ : P.parts))]
      congr 1
      refine Finset.prod_bij (fun K hK => (⟨K.1, hav ▸ Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_erase.mp hK).1 (Subtype.ext h), K.2⟩⟩ : (P.avoid J).parts))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : (P.avoid J).parts → Finset ι) h))
        ?_ ?_
      · intro K _
        have hK' : K.1 ∈ P.parts.erase J := hav ▸ K.2
        refine ⟨⟨K.1, (Finset.mem_erase.mp hK').2⟩, ?_, Subtype.ext rfl⟩
        exact Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_erase.mp hK').1 (congrArg Subtype.val h), Finset.mem_univ _⟩
      · intro K _
        simp only [a', restrict_restrict]
  let ePlus : Fin Iplus.card ≃ Iplus := Iplus.equivFin.symm
  let eMinus : Fin Iminus.card ≃ Iminus := Iminus.equivFin.symm
  have hfactor' : ∀ j : Fin Iplus.card,
      ∃ (A : Tensor X F (s \ J)) (B : Tensor X F J),
        HasRRankOne (R_comp R J) A ∧ f (ePlus j).1 = mulSplit hJ A B :=
    fun j => hfactor (ePlus j).1 (ePlus j).2
  choose A₀ B₀ hA₀ hEq₀ using hfactor'
  let F_ : Fin Iminus.card → Tensor X F s := fun j => f (eMinus j).1
  have hF_ : ∀ j, HasRRankOne (R_minus R J) (F_ j) := by
    intro j
    have hnot : ¬ HasRRankOne (R_plus R J) (f (eMinus j).1) :=
      (Finset.mem_filter.mp (eMinus j).2).2
    rcases (hasRRankOne_def R _).mp (hf (eMinus j).1) with ⟨P, hPR, hPf⟩
    have hJnot : J ∉ P.parts := fun hJP =>
      hnot ((hasRRankOne_def (R_plus R J) _).mpr ⟨P, mem_R_plus.mpr ⟨hPR, hJP⟩, hPf⟩)
    exact (hasRRankOne_def (R_minus R J) _).mpr ⟨P, mem_R_minus.mpr ⟨hPR, hJnot⟩, hPf⟩
  have hsumPlus : (∑ i ∈ Iplus, f i) = ∑ j : Fin Iplus.card, mulSplit hJ (A₀ j) (B₀ j) := by
    rw [← Finset.sum_coe_sort Iplus f]
    rw [← Equiv.sum_comp ePlus (fun i : Iplus => f i.1)]
    refine Finset.sum_congr rfl fun j _ => hEq₀ j
  have hsumMinus : (∑ i ∈ Iminus, f i) = ∑ j : Fin Iminus.card, F_ j := by
    rw [← Finset.sum_coe_sort Iminus f]
    exact (Equiv.sum_comp eMinus (fun i : Iminus => f i.1)).symm
  rcases reduce_mulSplit_linearIndependent hJ A₀ B₀ hA₀ with
    ⟨r, A, B, hrle, hli, hA, hred⟩
  refine ⟨r, Iminus.card, A, B, F_, by omega, hli, hA, hF_, ?_⟩
  rw [hsum_split, hsumPlus, hsumMinus, hred]

end

end AuxiliaryFamiliesAndSplitting

section SubsetOrderProperties

variable {ι : Type*} [LinearOrder ι]

public section

/-- The maximal part `jMax R hR hs` is a subset of `s`. -/
theorem jMax_subset {s : Finset ι} {R : Finset (Finpartition s)}
    (hR : R.Nonempty) (hs : s.Nonempty) : jMax R hR hs ⊆ s := by
  rcases mem_allParts.mp (jMax_mem R hR hs) with ⟨P, _, hJP⟩
  exact P.subset hJP

/-- If a nonempty family `R` on a nonempty set `s` is not the discrete family `R_tr s`, then
its maximal part `jMax R hR hs` has cardinality at least `2`. -/
theorem jMax_card_ge_two_of_ne_R_tr {s : Finset ι} {R : Finset (Finpartition s)}
    (hR : R.Nonempty) (hs : s.Nonempty) (hne : R ≠ R_tr s) :
    2 ≤ (jMax R hR hs).card := by
  have hexP : ∃ P ∈ R, P ≠ ⊥ := by
    by_contra hall
    push Not at hall
    apply hne
    ext P
    rw [mem_R_tr]
    constructor
    · exact hall P
    · rintro rfl
      rcases hR with ⟨Q, hQ⟩
      rwa [← hall Q hQ]
  rcases hexP with ⟨P, hPR, hPne⟩
  have hexK : ∃ K ∈ P.parts, 2 ≤ K.card := by
    by_contra hall
    push Not at hall
    apply hPne
    apply Finpartition.ext
    rw [Finpartition.parts_bot]
    ext K
    rw [Finset.mem_map]
    constructor
    · intro hK
      have hKne : K.Nonempty := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hK)
      have hlt : K.card < 2 := hall K hK
      have hcard1 : K.card = 1 := by have := hKne.card_pos; omega
      rcases Finset.card_eq_one.mp hcard1 with ⟨a, rfl⟩
      exact ⟨a, P.subset hK (Finset.mem_singleton_self a), rfl⟩
    · rintro ⟨a, ha, rfl⟩
      rcases P.exists_mem ha with ⟨L, hL, haL⟩
      have hLne : L.Nonempty := ⟨a, haL⟩
      have hlt : L.card < 2 := hall L hL
      have hcard1 : L.card = 1 := by have := hLne.card_pos; omega
      rcases Finset.card_eq_one.mp hcard1 with ⟨b, rfl⟩
      have hab : a = b := Finset.mem_singleton.mp haL
      rwa [hab]
  rcases hexK with ⟨K, hKP, hK2⟩
  have hle := card_le_of_subsetKey_le
    (subsetKey_le_jMax R hR hs (mem_allParts.mpr ⟨P, hPR, hKP⟩))
  omega

/-- Fragmenting `R₁` and `R₂` at `J = jMax (R₁ ∪ R₂)` strictly decreases `subsetKey` of the
maximal part of the union. -/
theorem jMax_R_prime_union_lt {s : Finset ι} {R₁ R₂ : Finset (Finpartition s)}
    (hR₁ : R₁.Nonempty) (hs : s.Nonempty)
    {J : Finset ι} (hJeq : J = jMax (R₁ ∪ R₂) (hR₁.mono Finset.subset_union_left) hs)
    (hJ : J ⊆ s) (hJ2 : 2 ≤ J.card) :
    subsetKey (jMax (R_prime R₁ J hJ ∪ R_prime R₂ J hJ)
      ((R_prime_nonempty hJ hJ2 hR₁).mono Finset.subset_union_left) hs) <
      subsetKey J := by
  have hU : (R₁ ∪ R₂).Nonempty := hR₁.mono Finset.subset_union_left
  have hstep : ∀ {R : Finset (Finpartition s)}, R ⊆ R₁ ∪ R₂ →
      ∀ P ∈ R_prime R J hJ, ∀ K ∈ P.parts, subsetKey K < subsetKey J := by
    intro R hRsub P hP K hKP
    rcases (mem_R_prime hJ).mp hP with hPm | hPn
    · rcases mem_R_minus.mp hPm with ⟨hPR, hJnot⟩
      have hKne : K ≠ J := fun h => hJnot (h ▸ hKP)
      have hle : subsetKey K ≤ subsetKey J := by
        rw [hJeq]
        exact subsetKey_le_jMax (R₁ ∪ R₂) hU hs (mem_allParts.mpr ⟨P, hRsub hPR, hKP⟩)
      exact lt_of_le_of_ne hle fun h => hKne (subsetKey_injective h)
    · rcases (mem_R_new hJ).mp hPn with ⟨Q', hQ', B, hB, rfl⟩
      rcases mem_R_comp.mp hQ' with ⟨Q, hQR, hJQ, rfl⟩
      rcases (mem_parts_extendBipartition hJ (Q.avoid J) B).mp hKP with hKq | hKb
      · rw [parts_avoid_of_mem hJQ] at hKq
        rcases Finset.mem_erase.mp hKq with ⟨hKne, hKQ⟩
        have hle : subsetKey K ≤ subsetKey J := by
          rw [hJeq]
          exact subsetKey_le_jMax (R₁ ∪ R₂) hU hs (mem_allParts.mpr ⟨Q, hRsub hQR, hKQ⟩)
        exact lt_of_le_of_ne hle fun h => hKne (subsetKey_injective h)
      · have hBcard : B.parts.card = 2 := mem_R_pr.mp hB
        have hKsub : K ⊆ J := B.subset hKb
        have hKne : K ≠ J := by
          intro hKJ
          have herase : (B.parts.erase K).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hKb, hBcard]
            omega
          rcases herase with ⟨L, hL⟩
          rcases Finset.mem_erase.mp hL with ⟨hLK, hLB⟩
          have hdisj : Disjoint L J := hKJ ▸ B.disjoint hLB hKb hLK
          have hLsub : L ⊆ J := B.subset hLB
          have hLe : L = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj ▸
            (Finset.inter_eq_left.mpr hLsub).symm
          exact B.ne_bot hLB hLe
        have hssub : K ⊂ J := ssubset_iff_subset_ne.mpr ⟨hKsub, hKne⟩
        exact subsetKey_lt_of_card_lt (Finset.card_lt_card hssub)
  let R' := R_prime R₁ J hJ ∪ R_prime R₂ J hJ
  have hR' : R'.Nonempty := (R_prime_nonempty hJ hJ2 hR₁).mono Finset.subset_union_left
  rcases mem_allParts.mp (jMax_mem R' hR' hs) with ⟨P, hPR', hKP⟩
  rcases Finset.mem_union.mp hPR' with hP1 | hP2
  · exact hstep Finset.subset_union_left P hP1 _ hKP
  · exact hstep Finset.subset_union_right P hP2 _ hKP

/-- Strict monotonicity of the filtered powerset count used for inductive progress on
`subsetKey`. -/
theorem card_filter_powerset_subsetKey_lt {s J J' : Finset ι} (hJ : J ⊆ s)
    (hJ2 : 2 ≤ J.card) (hJs : J.card < s.card) (hlt : subsetKey J' < subsetKey J) :
    (s.powerset.filter fun K =>
        2 ≤ K.card ∧ K.card < s.card ∧ subsetKey K ≤ subsetKey J').card <
      (s.powerset.filter fun K =>
        2 ≤ K.card ∧ K.card < s.card ∧ subsetKey K ≤ subsetKey J).card := by
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro K hK
    rcases Finset.mem_filter.mp hK with ⟨hKp, hK2, hKs, hKle⟩
    exact Finset.mem_filter.mpr ⟨hKp, hK2, hKs, hKle.trans (le_of_lt hlt)⟩
  · intro heq
    have hmem : J ∈ s.powerset.filter
        (fun K => 2 ≤ K.card ∧ K.card < s.card ∧ subsetKey K ≤ subsetKey J) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJ, hJ2, hJs, le_rfl⟩
    rw [← heq] at hmem
    exact not_lt_of_ge (Finset.mem_filter.mp hmem).2.2.2 hlt

/-- Cardinality bound on the non-trivial proper subsets `K ⊆ s` with `subsetKey K ≤ subsetKey J`. -/
theorem card_filter_powerset_subsetKey_le {s J : Finset ι} (hs : 2 ≤ s.card) :
    (s.powerset.filter fun K => 2 ≤ K.card ∧ K.card < s.card ∧ subsetKey K ≤ subsetKey J).card +
      s.card + 2 ≤ 2 ^ s.card := by
  let A := s.powerset.filter fun K => 2 ≤ K.card ∧ K.card < s.card ∧ subsetKey K ≤ subsetKey J
  let S := s.image (fun i => ({i} : Finset ι))
  let B := insert (∅ : Finset ι) (insert s S)
  have hAsub : A ⊆ s.powerset := Finset.filter_subset _ _
  have hBsub : B ⊆ s.powerset := by
    intro K hK
    simp only [B, S, Finset.mem_insert, Finset.mem_image] at hK
    rcases hK with rfl | rfl | ⟨i, hi, rfl⟩
    · exact Finset.mem_powerset.mpr (Finset.empty_subset s)
    · exact Finset.mem_powerset.mpr Finset.Subset.rfl
    · exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hi)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro K hKA hKB
    rcases Finset.mem_filter.mp hKA with ⟨_, hK2, hKs, _⟩
    simp only [B, S, Finset.mem_insert, Finset.mem_image] at hKB
    rcases hKB with rfl | rfl | ⟨i, _, rfl⟩
    · simp at hK2
    · exact lt_irrefl _ hKs
    · simp at hK2
  have hsNotS : s ∉ S := by
    intro hsS
    rcases Finset.mem_image.mp hsS with ⟨i, _, hi⟩
    have : s.card = 1 := by rw [← hi, Finset.card_singleton]
    omega
  have hemptyNot : (∅ : Finset ι) ∉ insert s S := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with h0 | hS
    · have : s.card = 0 := by rw [← h0, Finset.card_empty]
      omega
    · rcases Finset.mem_image.mp hS with ⟨i, _, hi⟩
      exact Finset.singleton_ne_empty i hi
  have hBcard : B.card = s.card + 2 := by
    simp only [B, Finset.card_insert_of_notMem hemptyNot, Finset.card_insert_of_notMem hsNotS]
    have hScard : S.card = s.card := Finset.card_image_of_injective s Finset.singleton_injective
    omega
  have hunion : (A ∪ B).card ≤ s.powerset.card :=
    Finset.card_le_card (Finset.union_subset hAsub hBsub)
  rw [Finset.card_union_of_disjoint hdisj, hBcard, Finset.card_powerset] at hunion
  omega

/-- Strict monotonicity of `jMaxIndex s` under `subsetKey`. -/
theorem jMaxIndex_lt_of_subsetKey_lt {s J J' : Finset ι}
    (hJs : J ⊆ s) (hJ2 : 2 ≤ J.card) (hJlt : J.card < s.card)
    (hlt : subsetKey J' < subsetKey J) :
    jMaxIndex s J' < jMaxIndex s J := by
  rw [jMaxIndex_def, jMaxIndex_def]
  exact card_filter_powerset_subsetKey_lt hJs hJ2 hJlt hlt

/-- Upper bound `jMaxIndex s J + s.card + 2 ≤ 2 ^ s.card` for `2 ≤ s.card`. -/
theorem jMaxIndex_le {s J : Finset ι} (hs : 2 ≤ s.card) :
    jMaxIndex s J + s.card + 2 ≤ 2 ^ s.card := by
  rw [jMaxIndex_def]
  exact card_filter_powerset_subsetKey_le hs

end

end SubsetOrderProperties

end Papers.arxiv_2310_11356
