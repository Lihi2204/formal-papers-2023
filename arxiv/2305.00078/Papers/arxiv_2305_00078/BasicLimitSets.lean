module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibai Aedo, Uwe Grimm, Ian Short, "Forward
   limit sets of semigroups of substitutions", arXiv:2305.00078 (v1),
   https://arxiv.org/abs/2305.00078. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00078.Defs
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Basic Forward Limit Sets, First-Letter Graphs, and Fixed-Letter-Free Growth

1-to-1 upstream recalls, definitional and `@[simp, grind =]` APIs for the core definitions of
`Papers.arxiv_2305_00078.Defs`, and the foundational theorems of Section 3 and Section 4 of
Ibai Aedo, Uwe Grimm, and Ian Short, *Forward limit sets of semigroups of substitutions*
(`arXiv:2305.00078v1`).
-/

public section

namespace Papers.arxiv_2305_00078

open Filter Function Set Topology
open scoped ENNReal

/-! ### 1. Upstream Word, Extended Word, and Substitution Recalls -/

section UpstreamRecalls

theorem isWordPrefix_iff_eq_or_exists_mul {A : Type*} {u v : FreeSemigroup A} :
    IsWordPrefix u v ↔ v = u ∨ ∃ c : FreeSemigroup A, v = u * c :=
  Combinatorics.isWordPrefix_iff_eq_or_exists_mul

theorem exists_subseq_prefix_mul {X : Type*} [Finite X] {u : ℕ → FreeSemigroup X}
    (hu : Tendsto (fun n ↦ (u n).length) atTop atTop) :
    ∃ (φ : ℕ → ℕ) (x : ℕ → X) (w : ℕ → FreeSemigroup X),
      StrictMono φ ∧
      ∀ n : ℕ, u (φ n) = wordOfList (List.ofFn fun i : Fin (n + 1) ↦ x i) (by simp) * w n :=
  Combinatorics.exists_subseq_prefix_mul hu

theorem exists_subseq_mul_reverse_prefix {X : Type*} [Finite X] {u : ℕ → FreeSemigroup X}
    (hu : Tendsto (fun n ↦ (u n).length) atTop atTop) :
    ∃ (φ : ℕ → ℕ) (x : ℕ → X) (w : ℕ → FreeSemigroup X),
      StrictMono φ ∧
      ∀ n : ℕ, u (φ n) =
        w n * wordReverse (wordOfList (List.ofFn fun i : Fin (n + 1) ↦ x i) (by simp)) :=
  Combinatorics.exists_subseq_mul_reverse_prefix hu

namespace WordExt

theorem coord_injective {A : Type*} : Injective (coord (A := A)) :=
  Combinatorics.WordExt.coord_injective

theorem range_coord {A : Type*} :
    range (coord (A := A)) =
      {z : ℕ → Option A | z 0 ≠ none ∧ ∀ k, z k = none → z (k + 1) = none} :=
  Combinatorics.WordExt.range_coord

theorem dist_eq_piNat {A : Type*} (u v : WordExt A) :
    dist u v = @dist (ℕ → Option A) PiNat.dist u.coord v.coord :=
  Combinatorics.WordExt.dist_eq_piNat u v

theorem dist_eq_of_ne {A : Type*} {u v : WordExt A} (h : u ≠ v) :
    dist u v = 1 / 2 ^ PiNat.firstDiff u.coord v.coord :=
  Combinatorics.WordExt.dist_eq_of_ne h

theorem eq_finite_of_dist_lt {A : Type*} {w : FreeSemigroup A} {v : WordExt A}
    (h : dist (.finite w) v < (1 / 2 : ℝ) ^ w.length) : v = .finite w :=
  Combinatorics.WordExt.eq_finite_of_dist_lt h

theorem isOpen_singleton_finite {A : Type*} (w : FreeSemigroup A) :
    IsOpen ({WordExt.finite w} : Set (WordExt A)) :=
  Combinatorics.WordExt.isOpen_singleton_finite w

theorem isOpen_range_finite {A : Type*} : IsOpen (range (finite (A := A))) :=
  Combinatorics.WordExt.isOpen_range_finite

theorem isClosed_range_infinite {A : Type*} : IsClosed (range (infinite (A := A))) :=
  Combinatorics.WordExt.isClosed_range_infinite

theorem tendsto_iff_forall_coord {A ι : Type*} {seq : ι → WordExt A} {l : Filter ι}
    {v : WordExt A} :
    Tendsto seq l (𝓝 v) ↔ ∀ k, ∀ᶠ n in l, (seq n).coord k = v.coord k :=
  Combinatorics.WordExt.tendsto_iff_forall_coord

theorem eventually_firstLetter_eq_of_tendsto {A ι : Type*} {seq : ι → WordExt A} {l : Filter ι}
    {v : WordExt A} (h : Tendsto seq l (𝓝 v)) :
    ∀ᶠ n in l, (seq n).firstLetter = v.firstLetter :=
  Combinatorics.WordExt.eventually_firstLetter_eq_of_tendsto h

theorem tendsto_length_atTop_of_tendsto_infinite {A : Type*} {w : ℕ → FreeSemigroup A}
    {x : ℕ → A} (h : Tendsto (fun n ↦ finite (w n)) atTop (𝓝 (.infinite x))) :
    Tendsto (fun n ↦ (w n).length) atTop atTop :=
  Combinatorics.WordExt.tendsto_length_atTop_of_tendsto_infinite h

theorem isometry_infinite {A : Type*} [TopologicalSpace A] [DiscreteTopology A] :
    @Isometry (ℕ → A) (WordExt A) PiNat.metricSpace.toPseudoEMetricSpace _
      (infinite (A := A)) :=
  Combinatorics.WordExt.isometry_infinite

theorem continuous_infinite {A : Type*} [TopologicalSpace A] [DiscreteTopology A] :
    Continuous (infinite (A := A)) :=
  Combinatorics.WordExt.continuous_infinite

theorem isClosedEmbedding_infinite {A : Type*} [TopologicalSpace A] [DiscreteTopology A] :
    Topology.IsClosedEmbedding (infinite (A := A)) :=
  Combinatorics.WordExt.isClosedEmbedding_infinite

theorem tendsto_infinite_iff {A ι : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {seq : ι → ℕ → A} {l : Filter ι} {x : ℕ → A} :
    Tendsto (fun n ↦ infinite (seq n)) l (𝓝 (.infinite x)) ↔ Tendsto seq l (𝓝 x) :=
  Combinatorics.WordExt.tendsto_infinite_iff

end WordExt

namespace Substitution

theorem hom_ext {A : Type*} {f g : Substitution A} (h : ∀ a : A, f (.of a) = g (.of a)) : f = g :=
  Combinatorics.Substitution.hom_ext h

theorem head_apply {A : Type*} (f : Substitution A) (w : FreeSemigroup A) :
    (f w).head = f.firstLetter w.head :=
  Combinatorics.Substitution.head_apply f w

theorem firstLetter_mul {A : Type*} (f g : Substitution A) (a : A) :
    (f * g).firstLetter a = f.firstLetter (g.firstLetter a) :=
  Combinatorics.Substitution.firstLetter_mul f g a

theorem length_apply_eq_sum {A : Type*} (f : Substitution A) (w : FreeSemigroup A) :
    (f w).length = ((wordToList w).map fun a ↦ (f (.of a)).length).sum :=
  Combinatorics.Substitution.length_apply_eq_sum f w

theorem one_le_length_apply {A : Type*} (f : Substitution A) (w : FreeSemigroup A) :
    1 ≤ (f w).length :=
  Combinatorics.Substitution.one_le_length_apply f w

theorem length_le_length_apply {A : Type*} (f : Substitution A) (w : FreeSemigroup A) :
    w.length ≤ (f w).length :=
  Combinatorics.Substitution.length_le_length_apply f w

theorem actInf_prependWord_of {A : Type*} (f : Substitution A) (a : A) (x : ℕ → A) :
    f.actInf (PiNat.prependWord [a] x) =
      PiNat.prependWord (wordToList (f (.of a))) (f.actInf x) :=
  Combinatorics.Substitution.actInf_prependWord_of f a x

theorem actInf_prependWord_wordToList {A : Type*} (f : Substitution A) (w : FreeSemigroup A)
    (x : ℕ → A) :
    f.actInf (PiNat.prependWord (wordToList w) x) =
      PiNat.prependWord (wordToList (f w)) (f.actInf x) :=
  Combinatorics.Substitution.actInf_prependWord_wordToList f w x

theorem actInf_one {A : Type*} (x : ℕ → A) : (1 : Substitution A).actInf x = x :=
  Combinatorics.Substitution.actInf_one x

theorem actInf_mul {A : Type*} (f g : Substitution A) (x : ℕ → A) :
    (f * g).actInf x = f.actInf (g.actInf x) :=
  Combinatorics.Substitution.actInf_mul f g x

theorem actInf_zero {A : Type*} (f : Substitution A) (x : ℕ → A) :
    f.actInf x 0 = f.firstLetter (x 0) :=
  Combinatorics.Substitution.actInf_zero f x

theorem actExt_ofLetter {A : Type*} (f : Substitution A) (a : A) :
    f.actExt (.ofLetter a) = .finite (f (.of a)) :=
  Combinatorics.Substitution.actExt_ofLetter f a

theorem actExt_one {A : Type*} (u : WordExt A) : (1 : Substitution A).actExt u = u :=
  Combinatorics.Substitution.actExt_one u

theorem actExt_mul {A : Type*} (f g : Substitution A) (u : WordExt A) :
    (f * g).actExt u = f.actExt (g.actExt u) :=
  Combinatorics.Substitution.actExt_mul f g u

theorem firstLetter_actExt {A : Type*} (f : Substitution A) (u : WordExt A) :
    (f.actExt u).firstLetter = f.firstLetter u.firstLetter :=
  Combinatorics.Substitution.firstLetter_actExt f u

theorem dist_actExt_le_two_pow_length {A : Type*} (f : Substitution A) {u v : WordExt A}
    (h : u.firstLetter = v.firstLetter) :
    dist (f.actExt u) (f.actExt v) ≤ 1 / 2 ^ (f (.of u.firstLetter)).length :=
  Combinatorics.Substitution.dist_actExt_le_two_pow_length f h

theorem dist_actExt_le_of_firstLetter_eq {A : Type*} (f : Substitution A) {u v : WordExt A}
    (h : u.firstLetter = v.firstLetter) :
    dist (f.actExt u) (f.actExt v) ≤ dist u v :=
  Combinatorics.Substitution.dist_actExt_le_of_firstLetter_eq f h

theorem continuous_actExt {A : Type*} (f : Substitution A) : Continuous f.actExt :=
  Combinatorics.Substitution.continuous_actExt f

theorem continuous_actInf {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (f : Substitution A) : Continuous f.actInf :=
  Combinatorics.Substitution.continuous_actInf f

theorem injective_of_prefixFree {A : Type*} {f : Substitution A} (hf : f.IsPrefixFreeOnLetters) :
    Injective f :=
  Combinatorics.Substitution.injective_of_prefixFree hf

theorem injective_actInf_of_prefixFree {A : Type*} {f : Substitution A}
    (hf : f.IsPrefixFreeOnLetters) : Injective f.actInf :=
  Combinatorics.Substitution.injective_actInf_of_prefixFree hf

theorem injective_actExt_of_prefixFree {A : Type*} {f : Substitution A}
    (hf : f.IsPrefixFreeOnLetters) : Injective f.actExt :=
  Combinatorics.Substitution.injective_actExt_of_prefixFree hf

theorem apply_of_firstLetter_eq_of_length_eq {A : Type*} (f : Substitution A)
    {u : FreeSemigroup A} (hlen : (f u).length = u.length) (hhead : (f u).head = u.head) :
    f (.of u.head) = .of u.head :=
  Combinatorics.Substitution.apply_of_firstLetter_eq_of_length_eq f hlen hhead

theorem exists_fixed_letter_iff_exists_fixed_word {A : Type*} (f : Substitution A) :
    (∃ a : A, f (.of a) = .of a) ↔ ∃ w : FreeSemigroup A, f w = w :=
  Combinatorics.Substitution.exists_fixed_letter_iff_exists_fixed_word f

theorem existsUnique_fixed_actInf {A : Type*} {f : Substitution A} (hf : f.IsFixedLetterFree)
    {a : A} (ha : f.firstLetter a = a) : ∃! x : ℕ → A, x 0 = a ∧ f.actInf x = x :=
  Combinatorics.Substitution.existsUnique_fixed_actInf hf ha

theorem tendsto_pow_ofLetter_fixedPoint {A : Type*} {f : Substitution A}
    (hf : f.IsFixedLetterFree) {a : A} {x : ℕ → A} (hx0 : x 0 = a) (hx : f.actInf x = x) :
    Tendsto (fun n : ℕ ↦ (f ^ n).actExt (.ofLetter a)) atTop (𝓝 (.infinite x)) :=
  Combinatorics.Substitution.tendsto_pow_ofLetter_fixedPoint hf hx0 hx

theorem exists_pos_shift_iterate_actInf {A : Type*} (h : Substitution A) (y : ℕ → A) {k : ℕ}
    (hk : 0 < k) :
    ∃ ℓ : ℕ, 0 < ℓ ∧
      h.actInf ((SymbolicDynamics.FullShift.shift 1)^[k] y) =
        (SymbolicDynamics.FullShift.shift 1)^[ℓ] (h.actInf y) :=
  Combinatorics.Substitution.exists_pos_shift_iterate_actInf h y hk

theorem exists_shift_iterate_actInf {A : Type*} (h : Substitution A) (y : ℕ → A) (k : ℕ) :
    ∃ ℓ : ℕ,
      h.actInf ((SymbolicDynamics.FullShift.shift 1)^[k] y) =
        (SymbolicDynamics.FullShift.shift 1)^[ℓ] (h.actInf y) :=
  Combinatorics.Substitution.exists_shift_iterate_actInf h y k

end Substitution

theorem tendsto_actExt_of_firstLetter_eq {A : Type*} {xSeq ySeq : ℕ → WordExt A} {x : ℕ → A}
    {F : ℕ → Substitution A} (hfirst : ∀ n, (xSeq n).firstLetter = (ySeq n).firstLetter)
    (hx : Tendsto (fun n ↦ (F n).actExt (xSeq n)) atTop (𝓝 (.infinite x)))
    (hlen : Tendsto (fun n ↦ (F n (.of (xSeq n).firstLetter)).length) atTop atTop) :
    Tendsto (fun n ↦ (F n).actExt (ySeq n)) atTop (𝓝 (.infinite x)) :=
  Combinatorics.tendsto_actExt_of_firstLetter_eq hfirst hx hlen

end UpstreamRecalls

/-! ### 2. Definitional and `@[simp, grind =]` API for Core Definitions -/

section CoreAPI
variable {A : Type*}

theorem evalSubstWord_def (F : Set (Substitution A)) :
    evalSubstWord F = FreeSemigroup.lift Subtype.val := rfl
@[simp, grind =] theorem evalSubstWord_of (F : Set (Substitution A)) (f : F) :
    evalSubstWord F (.of f) = f.1 := rfl
theorem evalSubstWord_mem_closure (F : Set (Substitution A)) (w : FreeSemigroup F) :
    evalSubstWord F w ∈ Subsemigroup.closure F :=
  FreeSemigroup.recOnMul w (fun f ↦ Subsemigroup.subset_closure f.2) fun f _ _ ih ↦ by
    rw [map_mul, evalSubstWord_of]; exact mul_mem (Subsemigroup.subset_closure f.2) ih
@[simp, grind =] theorem range_evalSubstWord (F : Set (Substitution A)) :
    range (evalSubstWord F) = (Subsemigroup.closure F : Set (Substitution A)) := by
  apply Subset.antisymm
  · rintro _ ⟨w, rfl⟩; exact evalSubstWord_mem_closure F w
  · intro g hg; refine Subsemigroup.closure_induction (fun f hf ↦ ⟨.of ⟨f, hf⟩, rfl⟩) ?_ hg
    rintro _ _ _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩; exact ⟨w₁ * w₂, map_mul (evalSubstWord F) w₁ w₂⟩
theorem mem_closure_iff_exists_evalSubstWord {F : Set (Substitution A)} {g : Substitution A} :
    g ∈ Subsemigroup.closure F ↔ ∃ w : FreeSemigroup F, evalSubstWord F w = g := by
  rw [← SetLike.mem_coe, ← range_evalSubstWord, mem_range]

theorem semigroupOrbit_def (S : Subsemigroup (Substitution A)) (Y : Set (WordExt A)) :
    semigroupOrbit S Y = {v | ∃ s ∈ S, ∃ y ∈ Y, s.actExt y = v} := rfl
@[simp, grind =] theorem mem_semigroupOrbit {S : Subsemigroup (Substitution A)}
    {Y : Set (WordExt A)} {v : WordExt A} :
    v ∈ semigroupOrbit S Y ↔ ∃ s ∈ S, ∃ y ∈ Y, s.actExt y = v := Iff.rfl

theorem semigroupInfOrbit_def (S : Subsemigroup (Substitution A)) (X : Set (ℕ → A)) :
    semigroupInfOrbit S X = {y | ∃ s ∈ S, ∃ x ∈ X, s.actInf x = y} := rfl
@[simp, grind =] theorem mem_semigroupInfOrbit {S : Subsemigroup (Substitution A)}
    {X : Set (ℕ → A)} {y : ℕ → A} :
    y ∈ semigroupInfOrbit S X ↔ ∃ s ∈ S, ∃ x ∈ X, s.actInf x = y := Iff.rfl

theorem letterOrbit_def (S : Subsemigroup (Substitution A)) (B : Set A) :
    letterOrbit S B = semigroupOrbit S (WordExt.ofLetter '' B) := rfl
@[simp, grind =] theorem mem_letterOrbit {S : Subsemigroup (Substitution A)} {B : Set A}
    {v : WordExt A} :
    v ∈ letterOrbit S B ↔ ∃ s ∈ S, ∃ a ∈ B, s.actExt (.ofLetter a) = v := by simp [letterOrbit_def]
theorem letterOrbit_subset_range_finite (S : Subsemigroup (Substitution A)) (B : Set A) :
    letterOrbit S B ⊆ range (WordExt.finite (A := A)) := fun _ hv ↦ by
  rcases mem_letterOrbit.mp hv with ⟨s, _, a, _, rfl⟩; exact ⟨s (.of a), rfl⟩

theorem forwardLimitSetOf_def (S : Subsemigroup (Substitution A)) (B : Set A) :
    forwardLimitSetOf S B = closure (letterOrbit S B) \ letterOrbit S B := rfl
theorem forwardLimitSet_def (S : Subsemigroup (Substitution A)) :
    forwardLimitSet S = forwardLimitSetOf S univ := rfl
theorem infForwardLimitSetOf_def (S : Subsemigroup (Substitution A)) (B : Set A) :
    infForwardLimitSetOf S B = WordExt.infinite ⁻¹' forwardLimitSetOf S B := rfl
theorem infForwardLimitSet_def (S : Subsemigroup (Substitution A)) :
    infForwardLimitSet S = WordExt.infinite ⁻¹' forwardLimitSet S := rfl
@[simp, grind =] theorem infinite_mem_forwardLimitSetOf {S : Subsemigroup (Substitution A)}
    {B : Set A} {x : ℕ → A} :
    WordExt.infinite x ∈ forwardLimitSetOf S B ↔ x ∈ infForwardLimitSetOf S B := Iff.rfl
@[simp, grind =] theorem infinite_mem_forwardLimitSet {S : Subsemigroup (Substitution A)}
    {x : ℕ → A} : WordExt.infinite x ∈ forwardLimitSet S ↔ x ∈ infForwardLimitSet S := Iff.rfl
@[simp] theorem finite_notMem_forwardLimitSetOf (S : Subsemigroup (Substitution A)) (B : Set A)
    (w : FreeSemigroup A) : WordExt.finite w ∉ forwardLimitSetOf S B := by
  rintro ⟨hcl, hnot⟩
  obtain ⟨_, ⟨rfl, hmem⟩⟩ :=
    mem_closure_iff.mp hcl {WordExt.finite w} (WordExt.isOpen_singleton_finite w) rfl
  exact hnot hmem
theorem forwardLimitSetOf_eq_closure_inter_range_infinite (S : Subsemigroup (Substitution A))
    (B : Set A) :
    forwardLimitSetOf S B = closure (letterOrbit S B) ∩ range (WordExt.infinite (A := A)) := by
  ext u; cases u with
  | finite _ => simp
  | infinite x =>
    have hnot : WordExt.infinite x ∉ letterOrbit S B := fun h ↦ by
      rcases letterOrbit_subset_range_finite S B h with ⟨_, hw⟩; nomatch hw
    simp [forwardLimitSetOf_def, hnot]
theorem forwardLimitSetOf_subset_range_infinite (S : Subsemigroup (Substitution A)) (B : Set A) :
    forwardLimitSetOf S B ⊆ range (WordExt.infinite (A := A)) := by
  rw [forwardLimitSetOf_eq_closure_inter_range_infinite]; exact inter_subset_right
@[simp, grind =] theorem image_infinite_infForwardLimitSetOf (S : Subsemigroup (Substitution A))
    (B : Set A) : WordExt.infinite '' infForwardLimitSetOf S B = forwardLimitSetOf S B :=
  image_preimage_eq_of_subset (forwardLimitSetOf_subset_range_infinite S B)
theorem mem_infForwardLimitSetOf_iff_mem_closure {S : Subsemigroup (Substitution A)} {B : Set A}
    {x : ℕ → A} :
    x ∈ infForwardLimitSetOf S B ↔ WordExt.infinite x ∈ closure (letterOrbit S B) := by
  rw [← infinite_mem_forwardLimitSetOf, forwardLimitSetOf_eq_closure_inter_range_infinite]; simp
theorem isClosed_forwardLimitSetOf (S : Subsemigroup (Substitution A)) (B : Set A) :
    IsClosed (forwardLimitSetOf S B) := by
  rw [forwardLimitSetOf_eq_closure_inter_range_infinite]
  exact isClosed_closure.inter WordExt.isClosed_range_infinite
theorem isClosed_infForwardLimitSetOf [TopologicalSpace A] [DiscreteTopology A]
    (S : Subsemigroup (Substitution A)) (B : Set A) : IsClosed (infForwardLimitSetOf S B) :=
  (isClosed_forwardLimitSetOf S B).preimage WordExt.continuous_infinite

theorem isSemigroupInvariant_def (S : Subsemigroup (Substitution A)) (X : Set (ℕ → A)) :
    IsSemigroupInvariant S X = ∀ g ∈ S, ∀ x ∈ X, g.actInf x ∈ X := rfl
@[simp, grind =] theorem isSemigroupInvariant_iff {S : Subsemigroup (Substitution A)}
    {X : Set (ℕ → A)} : IsSemigroupInvariant S X ↔ ∀ g ∈ S, ∀ x ∈ X, g.actInf x ∈ X := Iff.rfl

theorem isStronglySemigroupInvariant_def (S : Subsemigroup (Substitution A)) (X : Set (ℕ → A)) :
    IsStronglySemigroupInvariant S X = (semigroupInfOrbit S X = X) := rfl
@[simp, grind =] theorem isStronglySemigroupInvariant_iff {S : Subsemigroup (Substitution A)}
    {X : Set (ℕ → A)} : IsStronglySemigroupInvariant S X ↔ semigroupInfOrbit S X = X := Iff.rfl
theorem IsStronglySemigroupInvariant.isSemigroupInvariant {S : Subsemigroup (Substitution A)}
    {X : Set (ℕ → A)} (h : IsStronglySemigroupInvariant S X) : IsSemigroupInvariant S X := by
  rw [isSemigroupInvariant_iff]; intro g hg x hx
  rw [← isStronglySemigroupInvariant_iff.mp h]; exact mem_semigroupInfOrbit.mpr ⟨g, hg, x, hx, rfl⟩

theorem isMinimalClosedSemigroupInvariant_def [TopologicalSpace A]
    (S : Subsemigroup (Substitution A)) (X : Set (ℕ → A)) :
    IsMinimalClosedSemigroupInvariant S X =
      (X.Nonempty ∧ IsClosed X ∧ IsSemigroupInvariant S X ∧
        ∀ Y : Set (ℕ → A), Y.Nonempty → IsClosed Y → IsSemigroupInvariant S Y → Y ⊆ X → Y = X) :=
  rfl
@[simp, grind =] theorem isMinimalClosedSemigroupInvariant_iff [TopologicalSpace A]
    {S : Subsemigroup (Substitution A)} {X : Set (ℕ → A)} :
    IsMinimalClosedSemigroupInvariant S X ↔
      X.Nonempty ∧ IsClosed X ∧ IsSemigroupInvariant S X ∧
        ∀ Y : Set (ℕ → A), Y.Nonempty → IsClosed Y → IsSemigroupInvariant S Y → Y ⊆ X → Y = X :=
  Iff.rfl

theorem firstLettersInf_def (X : Set (ℕ → A)) : firstLettersInf X = (fun x ↦ x 0) '' X := rfl
@[simp, grind =] theorem mem_firstLettersInf {X : Set (ℕ → A)} {a : A} :
    a ∈ firstLettersInf X ↔ ∃ x ∈ X, x 0 = a := Iff.rfl
theorem firstLettersExt_def (Y : Set (WordExt A)) :
    firstLettersExt Y = WordExt.firstLetter '' Y := rfl
@[simp, grind =] theorem mem_firstLettersExt {Y : Set (WordExt A)} {a : A} :
    a ∈ firstLettersExt Y ↔ ∃ u ∈ Y, u.firstLetter = a := Iff.rfl
@[simp, grind =] theorem firstLettersExt_image_infinite (X : Set (ℕ → A)) :
    firstLettersExt (WordExt.infinite '' X) = firstLettersInf X := by
  ext a; simp [firstLettersExt_def, firstLettersInf_def]

theorem hasFirstLetterWalk_def (F : Set (Substitution A)) (a b : A) :
    HasFirstLetterWalk F a b =
      ∃ p : Quiver.Path (V := FirstLetterVertex F) ⟨a⟩ ⟨b⟩, 0 < p.length := rfl
theorem HasFirstLetterWalk.trans {F : Set (Substitution A)} {a b c : A}
    (hab : HasFirstLetterWalk F a b) (hbc : HasFirstLetterWalk F b c) :
    HasFirstLetterWalk F a c := by
  rcases hab with ⟨p₁, hp₁⟩; rcases hbc with ⟨p₂, _⟩; exact ⟨p₁.comp p₂, by simp [hp₁]⟩
theorem hasFirstLetterWalk_iff_exists_mem_closure {F : Set (Substitution A)} {a b : A} :
    HasFirstLetterWalk F a b ↔ ∃ g ∈ Subsemigroup.closure F, g.firstLetter a = b := by
  constructor
  · rintro ⟨p, hp⟩
    have haux : ∀ {u : FirstLetterVertex F} (q : Quiver.Path (⟨a⟩ : FirstLetterVertex F) u),
        0 < q.length → ∃ g ∈ Subsemigroup.closure F, g.firstLetter a = u.toLetter := by
      intro u q; induction q with
      | nil => intro h; simp at h
      | @cons v w q e ih =>
        intro _; rcases eq_zero_or_pos q.length with h0 | hpos
        · obtain rfl : (⟨a⟩ : FirstLetterVertex F) = v := Quiver.Path.eq_of_length_zero q h0
          exact ⟨e.1, Subsemigroup.subset_closure e.2.1, e.2.2⟩
        · obtain ⟨g, hg, hga⟩ := ih hpos
          exact ⟨e.1 * g, mul_mem (Subsemigroup.subset_closure e.2.1) hg, by
            rw [Substitution.firstLetter_mul, hga, e.2.2]⟩
    exact haux p hp
  · rintro ⟨g, hg, rfl⟩
    have hwalk : ∀ h ∈ Subsemigroup.closure F, ∀ x : A,
        HasFirstLetterWalk F x (h.firstLetter x) := fun h hh ↦
      Subsemigroup.closure_induction
        (fun f hf x ↦
          let e : (⟨x⟩ : FirstLetterVertex F) ⟶ ⟨f.firstLetter x⟩ := ⟨f, hf, rfl⟩
          ⟨e.toPath, by simp⟩)
        (fun f₁ f₂ _ _ ih₁ ih₂ x ↦ by
          rw [Substitution.firstLetter_mul]; exact (ih₂ x).trans (ih₁ (f₂.firstLetter x))) hh
    exact hwalk g hg a

theorem firstLetterStronglyConnected_def (F : Set (Substitution A)) (a b : A) :
    FirstLetterStronglyConnected F a b = (HasFirstLetterWalk F a b ∧ HasFirstLetterWalk F b a) :=
  rfl
@[simp, grind =] theorem firstLetterStronglyConnected_iff {F : Set (Substitution A)} {a b : A} :
    FirstLetterStronglyConnected F a b ↔ HasFirstLetterWalk F a b ∧ HasFirstLetterWalk F b a :=
  Iff.rfl
theorem firstLetterRecurrentVertices_def (F : Set (Substitution A)) :
    firstLetterRecurrentVertices F = {a : A | FirstLetterStronglyConnected F a a} := rfl
@[simp, grind =] theorem mem_firstLetterRecurrentVertices {F : Set (Substitution A)} {a : A} :
    a ∈ firstLetterRecurrentVertices F ↔ HasFirstLetterWalk F a a := by
  simp [firstLetterRecurrentVertices_def]
theorem isFirstLetterSCC_def (F : Set (Substitution A)) (C : Set A) :
    IsFirstLetterSCC F C = ∃ a ∈ firstLetterRecurrentVertices F,
      C = {b ∈ firstLetterRecurrentVertices F | FirstLetterStronglyConnected F a b} := rfl
@[simp, grind =] theorem isFirstLetterSCC_iff {F : Set (Substitution A)} {C : Set A} :
    IsFirstLetterSCC F C ↔ ∃ a ∈ firstLetterRecurrentVertices F,
      C = {b ∈ firstLetterRecurrentVertices F | FirstLetterStronglyConnected F a b} := Iff.rfl
theorem isTerminalFirstLetterSCC_def (F : Set (Substitution A)) (C : Set A) :
    IsTerminalFirstLetterSCC F C =
      (IsFirstLetterSCC F C ∧ ∀ a ∈ C, ∀ b : A, HasFirstLetterWalk F a b → b ∈ C) := rfl
@[simp, grind =] theorem isTerminalFirstLetterSCC_iff_closure {F : Set (Substitution A)}
    {C : Set A} :
    IsTerminalFirstLetterSCC F C ↔
      IsFirstLetterSCC F C ∧ ∀ a ∈ C, ∀ g ∈ Subsemigroup.closure F, g.firstLetter a ∈ C := by
  rw [isTerminalFirstLetterSCC_def]
  refine and_congr_right fun _ ↦ ⟨fun h a ha g hg ↦ ?_, fun h a ha b hab ↦ ?_⟩
  · exact h a ha (g.firstLetter a) (hasFirstLetterWalk_iff_exists_mem_closure.mpr ⟨g, hg, rfl⟩)
  · rcases hasFirstLetterWalk_iff_exists_mem_closure.mp hab with ⟨g, hg, rfl⟩; exact h a ha g hg

theorem isFixedLetterFreeSemigroup_def (S : Subsemigroup (Substitution A)) :
    IsFixedLetterFreeSemigroup S = ∀ f ∈ S, f.IsFixedLetterFree := rfl
@[simp, grind =] theorem isFixedLetterFreeSemigroup_iff {S : Subsemigroup (Substitution A)} :
    IsFixedLetterFreeSemigroup S ↔ ∀ f ∈ S, f.IsFixedLetterFree := Iff.rfl

private def repeatGenWord {X : Type*} (x : X) : ℕ → FreeSemigroup X
  | 0 => .of x | n + 1 => .of x * repeatGenWord x n
private lemma length_repeatGenWord {X : Type*} (x : X) (n : ℕ) :
    (repeatGenWord x n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [repeatGenWord, FreeSemigroup.length_mul, FreeSemigroup.length_of, ih, Nat.add_comm]

theorem minWordImageLength_def (F : Set (Substitution A)) (n : ℕ) (a : A) :
    minWordImageLength F n a = sInf ((fun w : {w : FreeSemigroup F // w.length = n + 1} ↦
      (evalSubstWord F w.1 (.of a)).length) '' univ) := rfl
theorem minWordImageLength_le {F : Set (Substitution A)} {n : ℕ} {w : FreeSemigroup F}
    (hw : w.length = n + 1) (a : A) :
    minWordImageLength F n a ≤ (evalSubstWord F w (.of a)).length :=
  Nat.sInf_le ⟨⟨w, hw⟩, mem_univ _, rfl⟩
theorem exists_word_length_eq_minWordImageLength {F : Set (Substitution A)} (hFne : F.Nonempty)
    (n : ℕ) (a : A) :
    ∃ w : FreeSemigroup F,
      w.length = n + 1 ∧ (evalSubstWord F w (.of a)).length = minWordImageLength F n a := by
  rcases hFne with ⟨f, hf⟩
  have hne : ((fun w : {w : FreeSemigroup F // w.length = n + 1} ↦
      (evalSubstWord F w.1 (.of a)).length) '' univ).Nonempty :=
    ⟨_, ⟨⟨repeatGenWord ⟨f, hf⟩ n, length_repeatGenWord _ n⟩, mem_univ _, rfl⟩⟩
  obtain ⟨⟨w, hw⟩, -, heq⟩ := (mem_image _ _ _).mp (Nat.sInf_mem hne); exact ⟨w, hw, heq⟩

theorem prefixComp_def (f : ℕ → Substitution A) (n : ℕ) :
    prefixComp f n = match n with | 0 => f 0 | m + 1 => prefixComp f m * f (m + 1) := by
  cases n <;> rfl
@[simp, grind =] theorem prefixComp_zero (f : ℕ → Substitution A) : prefixComp f 0 = f 0 := rfl
@[simp, grind =] theorem prefixComp_succ (f : ℕ → Substitution A) (n : ℕ) :
    prefixComp f (n + 1) = prefixComp f n * f (n + 1) := rfl

theorem isSAdicLimit_def (F : Set (Substitution A)) (x : ℕ → A) :
    IsSAdicLimit F x = ∃ (f : ℕ → Substitution A) (a : ℕ → A), (∀ n, f n ∈ F) ∧
      Tendsto (fun n ↦ (prefixComp f n).actExt (.ofLetter (a n))) atTop (𝓝 (.infinite x)) := rfl
@[simp, grind =] theorem isSAdicLimit_iff {F : Set (Substitution A)} {x : ℕ → A} :
    IsSAdicLimit F x ↔ ∃ (f : ℕ → Substitution A) (a : ℕ → A), (∀ n, f n ∈ F) ∧
      Tendsto (fun n ↦ (prefixComp f n).actExt (.ofLetter (a n))) atTop (𝓝 (.infinite x)) :=
  Iff.rfl
theorem sAdicLimitSet_def (F : Set (Substitution A)) :
    sAdicLimitSet F = {x | IsSAdicLimit F x} := rfl
@[simp, grind =] theorem mem_sAdicLimitSet {F : Set (Substitution A)} {x : ℕ → A} :
    x ∈ sAdicLimitSet F ↔ IsSAdicLimit F x := Iff.rfl

theorem semigroupFixedPoints_def (S : Subsemigroup (Substitution A)) :
    semigroupFixedPoints S = {u | ∃ f ∈ S, f.actExt u = u} := rfl
@[simp, grind =] theorem mem_semigroupFixedPoints {S : Subsemigroup (Substitution A)}
    {u : WordExt A} : u ∈ semigroupFixedPoints S ↔ ∃ f ∈ S, f.actExt u = u := Iff.rfl
theorem semigroupInfFixedPoints_def (S : Subsemigroup (Substitution A)) :
    semigroupInfFixedPoints S = {x | ∃ f ∈ S, f.actInf x = x} := rfl
@[simp, grind =] theorem mem_semigroupInfFixedPoints {S : Subsemigroup (Substitution A)}
    {x : ℕ → A} : x ∈ semigroupInfFixedPoints S ↔ ∃ f ∈ S, f.actInf x = x := Iff.rfl

theorem sigmaSet_def (S : Subsemigroup (Substitution A)) (a : A) :
    sigmaSet S a = {u | ∃ x : ℕ → A, u = .infinite x ∧ x 0 = a ∧
      ∃ g : ℕ → Substitution A, (∀ n, g n ∈ S) ∧
        Tendsto (fun n ↦ (prefixComp g n).actExt (.ofLetter a)) atTop (𝓝 (.infinite x))} := rfl
@[simp, grind =] theorem mem_sigmaSet {S : Subsemigroup (Substitution A)} {a : A}
    {u : WordExt A} :
    u ∈ sigmaSet S a ↔ ∃ x : ℕ → A, u = .infinite x ∧ x 0 = a ∧
      ∃ g : ℕ → Substitution A, (∀ n, g n ∈ S) ∧
        Tendsto (fun n ↦ (prefixComp g n).actExt (.ofLetter a)) atTop (𝓝 (.infinite x)) :=
  Iff.rfl

theorem substSetLength_def (F : Set (Substitution A)) :
    substSetLength F = sInf {n : ℕ | ∃ f ∈ F, ∃ a : A, (f (.of a)).length = n} := rfl
theorem substSetLength_le {F : Set (Substitution A)} {f : Substitution A} (hf : f ∈ F) (a : A) :
    substSetLength F ≤ (f (.of a)).length :=
  Nat.sInf_le ⟨f, hf, a, rfl⟩
theorem exists_length_eq_substSetLength [Nonempty A] {F : Set (Substitution A)}
    (hFne : F.Nonempty) :
    ∃ f ∈ F, ∃ a : A, (f (.of a)).length = substSetLength F := by
  rcases hFne with ⟨f₀, hf₀⟩; obtain ⟨a₀⟩ := ‹Nonempty A›
  exact Nat.sInf_mem (s := {n : ℕ | ∃ f ∈ F, ∃ a : A, (f (.of a)).length = n})
    ⟨(f₀ (.of a₀)).length, f₀, hf₀, a₀, rfl⟩
theorem one_le_substSetLength [Nonempty A] {F : Set (Substitution A)} (hFne : F.Nonempty) :
    1 ≤ substSetLength F := by
  obtain ⟨f, _, a, hlen⟩ := exists_length_eq_substSetLength hFne
  rw [← hlen]; exact f.one_le_length_apply (.of a)

theorem substCylinder_def (F : Set (Substitution A)) (w : FreeSemigroup F) (a : A) :
    substCylinder F w a = PiNat.wordCylinder (wordToList (evalSubstWord F w (.of a))) := rfl
@[simp, grind =] theorem mem_substCylinder_iff {F : Set (Substitution A)} {w : FreeSemigroup F}
    {a : A} {x : ℕ → A} :
    x ∈ substCylinder F w a ↔
      ∀ i (hi : i < (evalSubstWord F w (.of a)).length),
        x i = (wordToList (evalSubstWord F w (.of a)))[i]'(by
          rwa [Combinatorics.length_wordToList]) := by
  rw [substCylinder_def, PiNat.mem_wordCylinder_iff]
  exact ⟨fun h i hi ↦ h i (by rwa [Combinatorics.length_wordToList]),
    fun h i hi ↦ h i (by rwa [← Combinatorics.length_wordToList])⟩
theorem isClopen_substCylinder [TopologicalSpace A] [DiscreteTopology A]
    (F : Set (Substitution A)) (w : FreeSemigroup F) (a : A) :
    IsClopen (substCylinder F w a) := by
  rw [substCylinder_def]; exact PiNat.isClopen_wordCylinder _
theorem ediam_substCylinder_piNatMetricSpace [TopologicalSpace A] [DiscreteTopology A]
    [Nontrivial A] (F : Set (Substitution A)) (w : FreeSemigroup F) (a : A) :
    @Metric.ediam (ℕ → A)
      PiNat.metricSpace.toPseudoMetricSpace.toPseudoEMetricSpace.toEDist (substCylinder F w a) =
      (2⁻¹ : ℝ≥0∞) ^ (evalSubstWord F w (.of a)).length := by
  rw [substCylinder_def, PiNat.ediam_wordCylinder_piNatMetricSpace,
    Combinatorics.length_wordToList]

theorem semigroupHullOf_def [TopologicalSpace A] (S : Subsemigroup (Substitution A)) (a : A) :
    semigroupHullOf S a =
      closure (⋃ n : ℕ, (SymbolicDynamics.FullShift.shift 1)^[n] '' infForwardLimitSetOf S {a}) :=
  rfl
theorem semigroupHull_def [TopologicalSpace A] (S : Subsemigroup (Substitution A)) :
    semigroupHull S = ⋃ a : A, semigroupHullOf S a := rfl
@[simp, grind =] theorem mem_semigroupHull [TopologicalSpace A]
    {S : Subsemigroup (Substitution A)} {x : ℕ → A} :
    x ∈ semigroupHull S ↔ ∃ a : A, x ∈ semigroupHullOf S a := mem_iUnion
theorem isShiftInvariant_def (X : Set (ℕ → A)) :
    IsShiftInvariant X = (SymbolicDynamics.FullShift.shift 1 '' X ⊆ X) := rfl
@[simp, grind =] theorem isShiftInvariant_iff {X : Set (ℕ → A)} :
    IsShiftInvariant X ↔ SymbolicDynamics.FullShift.shift 1 '' X ⊆ X := Iff.rfl
theorem isIrreducibleSemigroup_def (S : Subsemigroup (Substitution A)) :
    IsIrreducibleSemigroup S = ∀ a b : A, ∃ f ∈ S, b ∈ wordToList (f (.of a)) := rfl
@[simp, grind =] theorem isIrreducibleSemigroup_iff {S : Subsemigroup (Substitution A)} :
    IsIrreducibleSemigroup S ↔ ∀ a b : A, ∃ f ∈ S, b ∈ wordToList (f (.of a)) := Iff.rfl

end CoreAPI

/-! ### 3. Section 3 Growth Characterization and Section 4 Limit-Set Properties -/

section GrowthAndLimitSets
variable {A : Type*}

private lemma one_le_length_word (w : FreeSemigroup A) : 1 ≤ w.length :=
  Nat.succ_le_succ (Nat.zero_le _)

private def repeatWordPow {X : Type*} (v : FreeSemigroup X) : ℕ → FreeSemigroup X
  | 0 => v | k + 1 => v * repeatWordPow v k
private lemma length_repeatWordPow {X : Type*} (v : FreeSemigroup X) (k : ℕ) :
    (repeatWordPow v k).length = (k + 1) * v.length := by
  induction k with
  | zero => simp [repeatWordPow]
  | succ k ih => rw [repeatWordPow, FreeSemigroup.length_mul, ih]; ring

/-- Over a finite alphabet `A` and finite nonempty `F`, `Subsemigroup.closure F` is
fixed-letter-free iff `minWordImageLength F n a → ∞` for every `a : A`. -/
theorem isFixedLetterFreeSemigroup_closure_iff_tendsto_minWordImageLength [Finite A]
    {F : Set (Substitution A)} (hFfin : F.Finite) (hFne : F.Nonempty) :
    IsFixedLetterFreeSemigroup (Subsemigroup.closure F) ↔
      ∀ a : A, Tendsto (fun n ↦ minWordImageLength F n a) atTop atTop := by
  constructor
  · intro hflf a; by_contra hnot
    rw [tendsto_atTop] at hnot; push Not at hnot; obtain ⟨N, hN⟩ := hnot
    choose idx hidx_ge hidx_lt using frequently_atTop.mp hN
    choose u hu_len hu_img using fun k ↦
      exists_word_length_eq_minWordImageLength hFne (idx k) a
    have hu_tendsto : Tendsto (fun k ↦ (u k).length) atTop atTop :=
      tendsto_atTop.mpr fun K ↦ eventually_atTop.mpr ⟨K, fun k hk ↦ by
        have := hidx_ge k; have := hu_len k; omega⟩
    have _ : Finite F := hFfin.to_subtype
    obtain ⟨φ, f, w, _, hw_eq⟩ := exists_subseq_mul_reverse_prefix hu_tendsto
    let revWord : ℕ → FreeSemigroup F := fun n ↦
      wordReverse (wordOfList (List.ofFn fun i : Fin (n + 1) ↦ f i) (by simp))
    let Fseq : ℕ → Substitution A := fun n ↦ evalSubstWord F (revWord n)
    have hrev_succ : ∀ n : ℕ, revWord (n + 1) = .of (f (n + 1)) * revWord n := fun n ↦ by
      apply Combinatorics.wordToList_injective
      rw [Combinatorics.wordToList_wordReverse, Combinatorics.wordToList_wordOfList,
        List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
        Combinatorics.wordToList_mul, Combinatorics.wordToList_of,
        Combinatorics.wordToList_wordReverse, Combinatorics.wordToList_wordOfList]; rfl
    have hFseq_succ : ∀ n : ℕ, Fseq (n + 1) = (f (n + 1)).1 * Fseq n := fun n ↦ by
      simp [Fseq, hrev_succ n]
    have hFseq_bound : ∀ n : ℕ, (Fseq n (.of a)).length ≤ N := fun n ↦ by
      have hle1 := (evalSubstWord F (w n)).length_le_length_apply (Fseq n (.of a))
      have heval : evalSubstWord F (w n) (Fseq n (.of a)) =
          evalSubstWord F (u (φ n)) (.of a) := by
        rw [hw_eq n, map_mul, Combinatorics.Substitution.mul_apply]
      have := congrArg FreeSemigroup.length heval
      have := hidx_lt (φ n); have := hu_img (φ n); omega
    let state : ℕ → Fin (N + 1) × A := fun n ↦
      (⟨(Fseq n (.of a)).length, Nat.lt_succ_of_le (hFseq_bound n)⟩, (Fseq n (.of a)).head)
    obtain ⟨n₁, n₂, hne, hpair⟩ := Finite.exists_ne_map_eq_of_infinite state
    wlog hlt : n₁ < n₂ generalizing n₁ n₂
    · exact this n₂ n₁ hne.symm hpair.symm (Nat.lt_of_le_of_ne (Nat.le_of_not_gt hlt) hne.symm)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hex_g : ∀ m : ℕ, ∃ g ∈ Subsemigroup.closure F, Fseq (n₁ + (m + 1)) = g * Fseq n₁ := by
      intro m; induction m with
      | zero => exact ⟨(f (n₁ + 1)).1, Subsemigroup.subset_closure (f (n₁ + 1)).2, hFseq_succ n₁⟩
      | succ m ih =>
        rcases ih with ⟨g, hg, hgm⟩
        refine ⟨(f (n₁ + (m + 1) + 1)).1 * g,
          mul_mem (Subsemigroup.subset_closure (f _).2) hg, ?_⟩
        rw [← Nat.add_assoc n₁ (m + 1) 1, hFseq_succ (n₁ + (m + 1)), hgm, mul_assoc]
    obtain ⟨g, hg_mem, hg_eq⟩ := hex_g d
    have hlen_eq : (g (Fseq n₁ (.of a))).length = (Fseq n₁ (.of a)).length := by
      simpa [state, Nat.add_assoc, hg_eq] using
        congrArg (fun p : Fin (N + 1) × A ↦ p.1.1) hpair.symm
    have hhead_eq : (g (Fseq n₁ (.of a))).head = (Fseq n₁ (.of a)).head := by
      simpa [state, Nat.add_assoc, hg_eq] using congrArg Prod.snd hpair.symm
    exact hflf g hg_mem _ (g.apply_of_firstLetter_eq_of_length_eq hlen_eq hhead_eq)
  · intro htend g hg a hga
    rcases mem_closure_iff_exists_evalSubstWord.mp hg with ⟨v, rfl⟩
    have hv_pos : 1 ≤ v.length := one_le_length_word v
    have hpow_fix : ∀ k : ℕ, evalSubstWord F (repeatWordPow v k) (.of a) = .of a := fun k ↦ by
      induction k with
      | zero => exact hga
      | succ k ih =>
        rw [repeatWordPow, map_mul, Combinatorics.Substitution.mul_apply, ih, hga]
    have hmin_le : ∀ k : ℕ, minWordImageLength F ((k + 1) * v.length - 1) a ≤ 1 := fun k ↦ by
      have hlen : (repeatWordPow v k).length = ((k + 1) * v.length - 1) + 1 := by
        rw [length_repeatWordPow]
        have : 1 ≤ (k + 1) * v.length := Nat.mul_pos (Nat.succ_pos k) hv_pos; omega
      exact (minWordImageLength_le hlen a).trans (by rw [hpow_fix k, FreeSemigroup.length_of])
    have hidx_tendsto : Tendsto (fun k : ℕ ↦ (k + 1) * v.length - 1) atTop atTop :=
      tendsto_atTop.mpr fun K ↦ eventually_atTop.mpr ⟨K, fun k hk ↦ by
        have := Nat.le_mul_of_pos_right (k + 1) hv_pos; omega⟩
    obtain ⟨k, hk⟩ := (((htend a).comp hidx_tendsto).eventually_ge_atTop 2).exists
    have hle := hmin_le k; dsimp at hk; omega

/-- Uniform word-image growth for a fixed-letter-free finitely generated semigroup. -/
theorem IsFixedLetterFreeSemigroup.tendsto_length_evalSubstWord_atTop [Finite A]
    {F : Set (Substitution A)} (hFfin : F.Finite)
    (hflf : IsFixedLetterFreeSemigroup (Subsemigroup.closure F)) {w : ℕ → FreeSemigroup F}
    {a : ℕ → A} (hw : Tendsto (fun n ↦ (w n).length) atTop atTop) :
    Tendsto (fun n ↦ (evalSubstWord F (w n) (.of (a n))).length) atTop atTop := by
  have hall := (isFixedLetterFreeSemigroup_closure_iff_tendsto_minWordImageLength hFfin
    ⟨(w 0).head.1, (w 0).head.2⟩).mp hflf
  refine tendsto_atTop.mpr fun K ↦ ?_
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_all.mpr fun b ↦ (hall b).eventually_ge_atTop K)
  filter_upwards [hw.eventually_ge_atTop (M + 1)] with n hn
  exact (hM ((w n).length - 1) (by omega) (a n)).trans (minWordImageLength_le (by omega) (a n))

/-- Nonemptiness of `infForwardLimitSetOf (Subsemigroup.closure F) B` for `B.Nonempty`. -/
theorem IsFixedLetterFreeSemigroup.nonempty_infForwardLimitSetOf [Finite A]
    {F : Set (Substitution A)} (hFfin : F.Finite) (hFne : F.Nonempty)
    (hflf : IsFixedLetterFreeSemigroup (Subsemigroup.closure F)) {B : Set A} (hB : B.Nonempty) :
    (infForwardLimitSetOf (Subsemigroup.closure F) B).Nonempty := by
  rcases hFne with ⟨f₀, hf₀⟩; rcases hB with ⟨b₀, hb₀⟩
  let w : ℕ → FreeSemigroup F := repeatGenWord ⟨f₀, hf₀⟩
  have hw_len : Tendsto (fun n ↦ (w n).length) atTop atTop :=
    tendsto_atTop.mpr fun K ↦ eventually_atTop.mpr ⟨K, fun n hn ↦ by
      rw [length_repeatGenWord]; omega⟩
  have himg_len := hflf.tendsto_length_evalSubstWord_atTop hFfin (a := fun _ ↦ b₀) hw_len
  let seq : ℕ → WordExt A := fun n ↦ (evalSubstWord F (w n)).actExt (.ofLetter b₀)
  obtain ⟨v, -, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.isSeqCompact (x := seq) fun _ ↦ mem_univ _
  cases v with
  | finite z =>
    have hev := hφ_lim.eventually ((WordExt.isOpen_singleton_finite z).mem_nhds rfl)
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      (hev.and ((himg_len.comp hφ_mono.tendsto_atTop).eventually_ge_atTop (z.length + 1)))
    obtain ⟨heq, hge⟩ := hK K le_rfl
    simp only [seq, Substitution.actExt_ofLetter, Combinatorics.WordExt.finite.injEq,
      Function.comp_apply] at heq hge
    have := congrArg FreeSemigroup.length heq; omega
  | infinite x =>
    refine ⟨x, mem_infForwardLimitSetOf_iff_mem_closure.mpr ?_⟩
    refine mem_closure_of_tendsto hφ_lim (Eventually.of_forall fun k ↦ ?_)
    exact mem_letterOrbit.mpr ⟨evalSubstWord F (w (φ k)), evalSubstWord_mem_closure F _,
      b₀, hb₀, rfl⟩

/-- Every substitution in `S` maps `forwardLimitSetOf S B` into itself. -/
theorem actExt_mem_forwardLimitSetOf {S : Subsemigroup (Substitution A)} {B : Set A}
    {g : Substitution A} (hg : g ∈ S) {u : WordExt A} (hu : u ∈ forwardLimitSetOf S B) :
    g.actExt u ∈ forwardLimitSetOf S B := by
  rw [forwardLimitSetOf_eq_closure_inter_range_infinite] at hu ⊢
  rcases hu with ⟨hcl, ⟨x, rfl⟩⟩
  refine ⟨closure_mono ?_ (image_closure_subset_closure_image g.continuous_actExt
    (mem_image_of_mem _ hcl)), ⟨g.actInf x, rfl⟩⟩
  rintro _ ⟨v, hv, rfl⟩; rcases mem_letterOrbit.mp hv with ⟨s, hs, a, ha, rfl⟩
  exact mem_letterOrbit.mpr ⟨g * s, mul_mem hg hs, a, ha, by simp⟩

/-- The forward limit set `infForwardLimitSetOf S B` is `S`-invariant. -/
theorem isSemigroupInvariant_infForwardLimitSetOf (S : Subsemigroup (Substitution A))
    (B : Set A) : IsSemigroupInvariant S (infForwardLimitSetOf S B) :=
  fun _ hg _ hx ↦ actExt_mem_forwardLimitSetOf hg hx

/-- Sequential characterization of `infForwardLimitSetOf S {a}` for a single letter `a`. -/
theorem mem_infForwardLimitSetOf_singleton_iff_exists_tendsto {S : Subsemigroup (Substitution A)}
    {a : A} {x : ℕ → A} :
    x ∈ infForwardLimitSetOf S {a} ↔
      ∃ seq : ℕ → Substitution A, (∀ n, seq n ∈ S) ∧
        Tendsto (fun n ↦ (seq n).actExt (.ofLetter a)) atTop (𝓝 (.infinite x)) := by
  rw [mem_infForwardLimitSetOf_iff_mem_closure, mem_closure_iff_seq_limit]; constructor
  · rintro ⟨u, hu_mem, hu_lim⟩
    choose seq hseq_mem hseq_eq using fun n ↦ (by simpa using hu_mem n :
      ∃ s ∈ S, s.actExt (.ofLetter a) = u n)
    exact ⟨seq, hseq_mem, by simpa only [hseq_eq] using hu_lim⟩
  · rintro ⟨seq, hseq_mem, hlim⟩
    exact ⟨fun n ↦ (seq n).actExt (.ofLetter a),
      fun n ↦ mem_letterOrbit.mpr ⟨seq n, hseq_mem n, a, rfl, rfl⟩, hlim⟩

/-- Over a finite alphabet `A`, `forwardLimitSetOf S B = ⋃ a ∈ B, forwardLimitSetOf S {a}`. -/
theorem forwardLimitSetOf_eq_biUnion [Finite A] (S : Subsemigroup (Substitution A)) (B : Set A) :
    forwardLimitSetOf S B = ⋃ a ∈ B, forwardLimitSetOf S {a} := by
  have horb : letterOrbit S B = ⋃ a ∈ B, letterOrbit S {a} := by
    ext v; simp only [mem_letterOrbit, mem_iUnion, mem_singleton_iff, exists_eq_left]
    exact ⟨fun ⟨s, hs, a, ha, hv⟩ ↦ ⟨a, ha, s, hs, hv⟩,
      fun ⟨a, ha, s, hs, hv⟩ ↦ ⟨s, hs, a, ha, hv⟩⟩
  simp_rw [forwardLimitSetOf_eq_closure_inter_range_infinite]
  rw [horb, B.toFinite.closure_biUnion, iUnion₂_inter]

/-- Over a finite alphabet `A`,
`infForwardLimitSetOf S B = ⋃ a ∈ B, infForwardLimitSetOf S {a}`. -/
theorem infForwardLimitSetOf_eq_biUnion [Finite A] (S : Subsemigroup (Substitution A))
    (B : Set A) : infForwardLimitSetOf S B = ⋃ a ∈ B, infForwardLimitSetOf S {a} := by
  rw [infForwardLimitSetOf_def, forwardLimitSetOf_eq_biUnion, preimage_iUnion₂]; rfl

/-- Over a finite alphabet `A`, `x ∈ infForwardLimitSetOf S B` if and only if there exist `a ∈ B`
and a sequence `seq` in `S` such that `(seq n).actExt (.ofLetter a) → .infinite x`. -/
theorem mem_infForwardLimitSetOf_iff_exists_tendsto [Finite A]
    {S : Subsemigroup (Substitution A)} {B : Set A} {x : ℕ → A} :
    x ∈ infForwardLimitSetOf S B ↔
      ∃ a ∈ B, ∃ seq : ℕ → Substitution A, (∀ n, seq n ∈ S) ∧
        Tendsto (fun n ↦ (seq n).actExt (.ofLetter a)) atTop (𝓝 (.infinite x)) := by
  rw [infForwardLimitSetOf_eq_biUnion]
  simp only [mem_iUnion, exists_prop, mem_infForwardLimitSetOf_singleton_iff_exists_tendsto]

end GrowthAndLimitSets

end Papers.arxiv_2305_00078
