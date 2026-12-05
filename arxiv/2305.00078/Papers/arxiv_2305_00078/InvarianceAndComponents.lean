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

public import Papers.arxiv_2305_00078.BasicLimitSets
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Semigroup Invariance and Terminal Components of Forward Limit Sets

First-letter graph inclusions and first-letter reconstruction (Section 4), strongly
semigroup-invariant and minimal closed semigroup-invariant sets (Section 1 and Section 6), and the
five-letter first-letter graph benchmark (Section 2) of Ibai Aedo, Uwe Grimm, and Ian Short,
*Forward limit sets of semigroups of substitutions* (`arXiv:2305.00078v1`).
-/

public section

namespace Papers.arxiv_2305_00078

open Filter Function Set Topology

/-! ### 1. First-Letter Graph Inclusions and First-Letter Reconstruction -/

section FirstLettersAndWalks

variable {A : Type*}

private lemma infForwardLimitSet_eq_univ (S : Subsemigroup (Substitution A)) :
    infForwardLimitSet S = infForwardLimitSetOf S univ := by
  rw [infForwardLimitSet_def, forwardLimitSet_def, infForwardLimitSetOf_def]

private lemma infForwardLimitSetOf_mono (S : Subsemigroup (Substitution A)) {B₁ B₂ : Set A}
    (h : B₁ ⊆ B₂) : infForwardLimitSetOf S B₁ ⊆ infForwardLimitSetOf S B₂ := by
  intro x hx
  rw [mem_infForwardLimitSetOf_iff_mem_closure] at hx ⊢
  refine closure_mono (fun v hv ↦ ?_) hx
  rcases mem_letterOrbit.mp hv with ⟨s, hs, a, ha, rfl⟩
  exact mem_letterOrbit.mpr ⟨s, hs, a, h ha, rfl⟩

/-- A directed walk in `G_F` from `a` to `b` reverses inclusion on singleton infinite-word
forward limit sets: `Λ(b) ⊆ Λ(a)`. -/
theorem infForwardLimitSetOf_singleton_subset_of_walk {F : Set (Substitution A)} {a b : A}
    (hab : HasFirstLetterWalk F a b) :
    infForwardLimitSetOf (Subsemigroup.closure F) {b} ⊆
      infForwardLimitSetOf (Subsemigroup.closure F) {a} := by
  rcases hasFirstLetterWalk_iff_exists_mem_closure.mp hab with ⟨g, hg, hgab⟩
  intro x hx
  rcases mem_infForwardLimitSetOf_singleton_iff_exists_tendsto.mp hx with ⟨seq, hseq, hlim⟩
  have hlen : Tendsto (fun n ↦ (seq n (.of b)).length) atTop atTop :=
    WordExt.tendsto_length_atTop_of_tendsto_infinite hlim
  have hlim' : Tendsto (fun n ↦ (seq n * g).actExt (.ofLetter a)) atTop (𝓝 (.infinite x)) := by
    have hact := tendsto_actExt_of_firstLetter_eq (xSeq := fun _ ↦ .ofLetter b)
      (ySeq := fun _ ↦ g.actExt (.ofLetter a)) (F := seq) (by simp [hgab]) hlim
      (by simpa using hlen)
    simpa only [Substitution.actExt_mul] using hact
  exact mem_infForwardLimitSetOf_singleton_iff_exists_tendsto.mpr
    ⟨fun n ↦ seq n * g, fun n ↦ mul_mem (hseq n) hg, hlim'⟩

/-- Extended-word form of `infForwardLimitSetOf_singleton_subset_of_walk`: a directed walk in `G_F`
from `a` to `b` implies `forwardLimitSetOf (Subsemigroup.closure F) {b} ⊆
forwardLimitSetOf (Subsemigroup.closure F) {a}`. -/
theorem forwardLimitSetOf_singleton_subset_of_walk {F : Set (Substitution A)} {a b : A}
    (hab : HasFirstLetterWalk F a b) :
    forwardLimitSetOf (Subsemigroup.closure F) {b} ⊆
      forwardLimitSetOf (Subsemigroup.closure F) {a} := by
  rw [← image_infinite_infForwardLimitSetOf, ← image_infinite_infForwardLimitSetOf]
  exact image_mono (infForwardLimitSetOf_singleton_subset_of_walk hab)

/-- Strongly connected letters in `G_F` have equal singleton infinite-word forward limit sets. -/
theorem infForwardLimitSetOf_singleton_eq_of_stronglyConnected {F : Set (Substitution A)}
    {a b : A} (hab : FirstLetterStronglyConnected F a b) :
    infForwardLimitSetOf (Subsemigroup.closure F) {a} =
      infForwardLimitSetOf (Subsemigroup.closure F) {b} :=
  Subset.antisymm (infForwardLimitSetOf_singleton_subset_of_walk hab.2)
    (infForwardLimitSetOf_singleton_subset_of_walk hab.1)

/-- Strongly connected letters in `G_F` have equal singleton extended-word forward limit sets. -/
theorem forwardLimitSetOf_singleton_eq_of_stronglyConnected {F : Set (Substitution A)}
    {a b : A} (hab : FirstLetterStronglyConnected F a b) :
    forwardLimitSetOf (Subsemigroup.closure F) {a} =
      forwardLimitSetOf (Subsemigroup.closure F) {b} :=
  Subset.antisymm (forwardLimitSetOf_singleton_subset_of_walk hab.2)
    (forwardLimitSetOf_singleton_subset_of_walk hab.1)

private lemma firstLetterStronglyConnected_symm {F : Set (Substitution A)} {a b : A}
    (h : FirstLetterStronglyConnected F a b) : FirstLetterStronglyConnected F b a :=
  firstLetterStronglyConnected_iff.mpr ⟨(firstLetterStronglyConnected_iff.mp h).2,
    (firstLetterStronglyConnected_iff.mp h).1⟩

private lemma firstLetterStronglyConnected_trans {F : Set (Substitution A)} {a b c : A}
    (hab : FirstLetterStronglyConnected F a b) (hbc : FirstLetterStronglyConnected F b c) :
    FirstLetterStronglyConnected F a c :=
  firstLetterStronglyConnected_iff.mpr
    ⟨(firstLetterStronglyConnected_iff.mp hab).1.trans (firstLetterStronglyConnected_iff.mp hbc).1,
      (firstLetterStronglyConnected_iff.mp hbc).2.trans (firstLetterStronglyConnected_iff.mp hab).2⟩

end FirstLettersAndWalks

section FirstLetterReconstruction

private lemma finite_setOf_word_length_le {X : Type*} [Finite X] (L : ℕ) :
    {v : FreeSemigroup X | v.length ≤ L}.Finite := by
  refine ((finite_lt_nat L).biUnion fun m _ ↦
    finite_range fun p : Fin (m + 1) → X ↦ wordOfList (List.ofFn p) (by simp)).subset ?_
  intro v hv
  have hv_le : v.length ≤ L := hv
  have hv1 : 1 ≤ v.length := by simpa using (1 : Substitution X).one_le_length_apply v
  refine mem_biUnion (x := v.length - 1) (show v.length - 1 < L by omega)
    ⟨fun i ↦ (wordToList v)[i.1]'(by rw [Combinatorics.length_wordToList]; omega), ?_⟩
  dsimp only
  apply Combinatorics.wordToList_injective
  rw [Combinatorics.wordToList_wordOfList]
  exact List.ext_getElem (by rw [List.length_ofFn, Combinatorics.length_wordToList]; omega)
    fun i _ _ ↦ List.getElem_ofFn _

private lemma tendsto_word_length_of_tendsto_actExt {A : Type*} {F : Set (Substitution A)}
    (hFfin : F.Finite) {w : ℕ → FreeSemigroup F} {b : A} {x : ℕ → A}
    (hlim : Tendsto (fun n ↦ (evalSubstWord F (w n)).actExt (.ofLetter b))
      atTop (𝓝 (.infinite x))) :
    Tendsto (fun n ↦ (w n).length) atTop atTop := by
  have _ : Finite F := hFfin.to_subtype
  have hlen : Tendsto (fun n ↦ (evalSubstWord F (w n) (.of b)).length) atTop atTop :=
    WordExt.tendsto_length_atTop_of_tendsto_infinite hlim
  refine tendsto_atTop.mpr fun L ↦ ?_
  obtain ⟨M, hM⟩ := ((finite_setOf_word_length_le (X := F) L).image
    fun v ↦ (evalSubstWord F v (.of b)).length).bddAbove
  filter_upwards [hlen.eventually_gt_atTop M] with n hn
  by_contra hnot
  exact hn.not_ge (hM ⟨w n, (not_le.mp hnot).le, rfl⟩)

private lemma word_eq_of_head_of_length_one {X : Type*} {w : FreeSemigroup X}
    (hw : w.length = 1) : w = .of w.head := by
  apply Combinatorics.wordToList_injective
  have hlen : (wordToList w).length = 1 := by rw [Combinatorics.length_wordToList, hw]
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
  have hhead : w.head = a := by
    have h0 := congrArg (fun l : List X ↦ l[0]?) ha
    rw [← Combinatorics.WordExt.coord_finite,
      Combinatorics.WordExt.coord_zero_eq_some_firstLetter,
      Combinatorics.WordExt.firstLetter_finite] at h0
    exact Option.some.inj (by simpa using h0)
  exact ha.trans (by rw [← hhead]; rfl)

variable {A : Type*} [Finite A]

private lemma exists_subseq_tendsto_infinite_mem {S : Subsemigroup (Substitution A)} {B : Set A}
    {b : A} (hb : b ∈ B) {seq : ℕ → Substitution A} (hseq : ∀ n, seq n ∈ S)
    (hlen : Tendsto (fun n ↦ (seq n (.of b)).length) atTop atTop) :
    ∃ (x : ℕ → A) (φ : ℕ → ℕ),
      StrictMono φ ∧ x ∈ infForwardLimitSetOf S B ∧
      Tendsto (fun k ↦ (seq (φ k)).actExt (.ofLetter b)) atTop (𝓝 (.infinite x)) := by
  obtain ⟨v, -, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.isSeqCompact (x := fun n ↦ (seq n).actExt (.ofLetter b)) fun _ ↦ mem_univ _
  cases v with
  | finite z =>
    have hev := hφ_lim.eventually ((WordExt.isOpen_singleton_finite z).mem_nhds rfl)
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      (hev.and ((hlen.comp hφ_mono.tendsto_atTop).eventually_ge_atTop (z.length + 1)))
    obtain ⟨heq, hge⟩ := hK K le_rfl
    simp only [Substitution.actExt_ofLetter, Combinatorics.WordExt.finite.injEq,
      Function.comp_apply] at heq hge
    have hlen_eq := congrArg FreeSemigroup.length heq
    omega
  | infinite x =>
    refine ⟨x, φ, hφ_mono, mem_infForwardLimitSetOf_iff_mem_closure.mpr ?_, hφ_lim⟩
    exact mem_closure_of_tendsto hφ_lim
      (Eventually.of_forall fun k ↦ mem_letterOrbit.mpr ⟨seq (φ k), hseq (φ k), b, hb, rfl⟩)

/-- Over a finite alphabet `A`, the forward limit set of any strongly connected component `C` of
`G_F` coincides with the singleton forward limit set of any letter `a ∈ C`. -/
theorem infForwardLimitSetOf_eq_singleton_of_isFirstLetterSCC {F : Set (Substitution A)}
    {C : Set A} (hC : IsFirstLetterSCC F C) {a : A} (ha : a ∈ C) :
    infForwardLimitSetOf (Subsemigroup.closure F) C =
      infForwardLimitSetOf (Subsemigroup.closure F) {a} := by
  rcases isFirstLetterSCC_iff.mp hC with ⟨a₀, -, rfl⟩
  rw [infForwardLimitSetOf_eq_biUnion]
  apply Subset.antisymm
  · refine iUnion₂_subset fun b hb ↦ ?_
    exact (infForwardLimitSetOf_singleton_eq_of_stronglyConnected
      (firstLetterStronglyConnected_trans (firstLetterStronglyConnected_symm hb.2) ha.2)).le
  · exact subset_biUnion_of_mem
      (u := fun b ↦ infForwardLimitSetOf (Subsemigroup.closure F) {b}) ha

/-- Over a finite alphabet `A`, if `Subsemigroup.closure F` is finitely generated and
fixed-letter-free, every infinite-word forward limit set `X = Λ(B)` satisfies
`X = Λ(firstLettersInf X)`. -/
theorem eq_infForwardLimitSetOf_firstLetters {F : Set (Substitution A)} (hFfin : F.Finite)
    (hflf : IsFixedLetterFreeSemigroup (Subsemigroup.closure F)) {X : Set (ℕ → A)}
    (hX : ∃ B : Set A, X = infForwardLimitSetOf (Subsemigroup.closure F) B) :
    X = infForwardLimitSetOf (Subsemigroup.closure F) (firstLettersInf X) := by
  let S := Subsemigroup.closure F
  rcases hX with ⟨B, rfl⟩
  apply Subset.antisymm
  · intro x hx
    rcases mem_infForwardLimitSetOf_iff_exists_tendsto.mp hx with ⟨b, hb, seq, hseq, hlim⟩
    choose w hw_eq using fun n ↦ mem_closure_iff_exists_evalSubstWord.mp (hseq n)
    have hw_lim : Tendsto (fun n ↦ (evalSubstWord F (w n)).actExt (.ofLetter b))
        atTop (𝓝 (.infinite x)) := by simpa only [hw_eq] using hlim
    have hw_len : Tendsto (fun n ↦ (w n).length) atTop atTop :=
      tendsto_word_length_of_tendsto_actExt hFfin hw_lim
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hw_len.eventually_ge_atTop 2)
    have hsplit : ∀ k : ℕ, ∃ u v : FreeSemigroup F,
        u.length = (w (k + N)).length / 2 ∧ w (k + N) = u * v := fun k ↦ by
      have hge := hN (k + N) (Nat.le_add_left N k)
      exact Combinatorics.exists_eq_mul_of_lt_length (by omega) (by omega)
    choose u v hu_len huv_eq using hsplit
    have hw_shift_len : Tendsto (fun k ↦ (w (k + N)).length) atTop atTop :=
      hw_len.comp (tendsto_add_atTop_nat N)
    have hu_tendsto : Tendsto (fun k ↦ (u k).length) atTop atTop :=
      tendsto_atTop.mpr fun K ↦ by
        filter_upwards [hw_shift_len.eventually_ge_atTop (2 * K + 2)] with k hk
        have hlen_u := hu_len k; omega
    have hv_tendsto : Tendsto (fun k ↦ (v k).length) atTop atTop :=
      tendsto_atTop.mpr fun K ↦ by
        filter_upwards [hw_shift_len.eventually_ge_atTop (2 * K + 2)] with k hk
        have hmul := congrArg FreeSemigroup.length (huv_eq k)
        rw [FreeSemigroup.length_mul, hu_len k] at hmul; omega
    have hv_img_len := hflf.tendsto_length_evalSubstWord_atTop hFfin (a := fun _ ↦ b) hv_tendsto
    obtain ⟨y, φ, hφ_mono, hy_mem, hφ_lim⟩ :=
      exists_subseq_tendsto_infinite_mem (S := S) hb
        (fun k ↦ evalSubstWord_mem_closure F (v k)) hv_img_len
    set c : A := y 0
    have hc_mem : c ∈ firstLettersInf (infForwardLimitSetOf S B) := ⟨y, hy_mem, rfl⟩
    obtain ⟨M, hM⟩ := eventually_atTop.mp (WordExt.eventually_firstLetter_eq_of_tendsto hφ_lim)
    let ψ : ℕ → ℕ := fun m ↦ φ (m + M)
    have hψ_tendsto : Tendsto ψ atTop atTop :=
      hφ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat M)
    have hfirst_eq : ∀ m, ((evalSubstWord F (v (ψ m))).actExt (.ofLetter b)).firstLetter =
        (WordExt.ofLetter c).firstLetter := fun m ↦ by
      simpa using hM (m + M) (Nat.le_add_left M m)
    have hprod_lim : Tendsto (fun m ↦ (evalSubstWord F (u (ψ m))).actExt
        ((evalSubstWord F (v (ψ m))).actExt (.ofLetter b))) atTop (𝓝 (.infinite x)) := by
      have hcomp := (hw_lim.comp (tendsto_add_atTop_nat N)).comp hψ_tendsto
      refine hcomp.congr fun m ↦ ?_
      dsimp only [Function.comp_apply]
      rw [huv_eq (ψ m), map_mul, Substitution.actExt_mul]
    have hu_img_len : Tendsto (fun m ↦ (evalSubstWord F (u (ψ m)) (.of c)).length) atTop atTop :=
      hflf.tendsto_length_evalSubstWord_atTop hFfin (a := fun _ ↦ c)
        (hu_tendsto.comp hψ_tendsto)
    have hc_lim : Tendsto (fun m ↦ (evalSubstWord F (u (ψ m))).actExt (.ofLetter c))
        atTop (𝓝 (.infinite x)) :=
      tendsto_actExt_of_firstLetter_eq hfirst_eq hprod_lim
        (by simpa only [hfirst_eq, Combinatorics.WordExt.firstLetter_ofLetter] using hu_img_len)
    exact mem_infForwardLimitSetOf_iff_exists_tendsto.mpr
      ⟨c, hc_mem, fun m ↦ evalSubstWord F (u (ψ m)),
        fun m ↦ evalSubstWord_mem_closure F _, hc_lim⟩
  · intro x hx
    rcases mem_infForwardLimitSetOf_iff_exists_tendsto.mp hx with ⟨a, ha, seq, hseq, hlim⟩
    rcases mem_firstLettersInf.mp ha with ⟨y, hy, rfl⟩
    have hlen : Tendsto (fun n ↦ (seq n (.of (y 0))).length) atTop atTop :=
      WordExt.tendsto_length_atTop_of_tendsto_infinite hlim
    have hy_lim : Tendsto (fun n ↦ (seq n).actExt (.infinite y)) atTop (𝓝 (.infinite x)) :=
      tendsto_actExt_of_firstLetter_eq (xSeq := fun _ ↦ .ofLetter (y 0))
        (ySeq := fun _ ↦ .infinite y) (F := seq) (fun _ ↦ rfl) hlim (by simpa using hlen)
    exact (isClosed_forwardLimitSetOf S B).mem_of_tendsto hy_lim
      (Eventually.of_forall fun n ↦ actExt_mem_forwardLimitSetOf (hseq n) hy)

/-- Extended-word form of `eq_infForwardLimitSetOf_firstLetters`: if `Y` is the forward limit set
of some letter subset under a finitely generated fixed-letter-free substitution semigroup, then
`Y = forwardLimitSetOf (Subsemigroup.closure F) (firstLettersExt Y)`. -/
theorem eq_forwardLimitSetOf_firstLetters {F : Set (Substitution A)} (hFfin : F.Finite)
    (hflf : IsFixedLetterFreeSemigroup (Subsemigroup.closure F)) {Y : Set (WordExt A)}
    (hY : ∃ B : Set A, Y = forwardLimitSetOf (Subsemigroup.closure F) B) :
    Y = forwardLimitSetOf (Subsemigroup.closure F) (firstLettersExt Y) := by
  rcases hY with ⟨B, rfl⟩
  let S := Subsemigroup.closure F
  have hfirst : firstLettersExt (forwardLimitSetOf S B) =
      firstLettersInf (infForwardLimitSetOf S B) := by
    rw [← image_infinite_infForwardLimitSetOf, firstLettersExt_image_infinite]
  have hinf := eq_infForwardLimitSetOf_firstLetters hFfin hflf
    (X := infForwardLimitSetOf S B) ⟨B, rfl⟩
  rw [hfirst, ← image_infinite_infForwardLimitSetOf, ← image_infinite_infForwardLimitSetOf, ← hinf]

end FirstLetterReconstruction

/-! ### 2. Strongly Semigroup-Invariant Sets and Minimal Closed Invariant Sets -/

section StrongInvariance

variable {A : Type*}

private lemma exists_backward_orbit_of_isStronglySemigroupInvariant
    {S : Subsemigroup (Substitution A)} {X : Set (ℕ → A)}
    (hX : IsStronglySemigroupInvariant S X) {x : ℕ → A} (hx : x ∈ X) :
    ∃ (f : ℕ → Substitution A) (xSeq : ℕ → ℕ → A),
      (∀ n, f n ∈ S) ∧ xSeq 0 = x ∧ (∀ n, xSeq n ∈ X) ∧
      ∀ n, xSeq n = (f n).actInf (xSeq (n + 1)) := by
  have hsurj : ∀ y : X, ∃ p : S × X, p.1.1.actInf p.2.1 = y.1 := fun y ↦ by
    have hy : y.1 ∈ semigroupInfOrbit S X := by
      rw [isStronglySemigroupInvariant_iff.mp hX]; exact y.2
    rcases mem_semigroupInfOrbit.mp hy with ⟨g, hg, z, hz, hgz⟩
    exact ⟨(⟨g, hg⟩, ⟨z, hz⟩), hgz⟩
  choose prev hprev using hsurj
  let chain : ℕ → X := Nat.rec ⟨x, hx⟩ fun _ cur ↦ (prev cur).2
  exact ⟨fun n ↦ (prev (chain n)).1.1, fun n ↦ (chain n).1,
    fun n ↦ (prev (chain n)).1.2, rfl, fun n ↦ (chain n).2,
    fun n ↦ (hprev (chain n)).symm⟩

/-- If `x ∈ infForwardLimitSetOf S B`, then there exist `a ∈ B` and `g ∈ S` such that
`g.firstLetter a = x 0`. -/
theorem exists_firstLetter_eq_of_mem_infForwardLimitSetOf {S : Subsemigroup (Substitution A)}
    {B : Set A} {x : ℕ → A} (hx : x ∈ infForwardLimitSetOf S B) :
    ∃ a ∈ B, ∃ g ∈ S, g.firstLetter a = x 0 := by
  obtain ⟨u, hu_mem, hu_lim⟩ :=
    mem_closure_iff_seq_limit.mp (mem_infForwardLimitSetOf_iff_mem_closure.mp hx)
  obtain ⟨m, hm⟩ := (WordExt.eventually_firstLetter_eq_of_tendsto hu_lim).exists
  rcases mem_letterOrbit.mp (hu_mem m) with ⟨g, hg, a, ha, hga⟩
  refine ⟨a, ha, g, hg, ?_⟩
  simpa [← hga] using hm

end StrongInvariance

section StrongInvarianceFiniteAlphabet

variable {A : Type*} [Finite A]

/-- Over a finite alphabet `A`, for any finitely generated fixed-letter-free substitution semigroup
`Subsemigroup.closure F` and letter `a : A`, the singleton forward limit set `Λ(a)` is strongly
semigroup-invariant. -/
theorem isStronglySemigroupInvariant_infForwardLimitSetOf_singleton {F : Set (Substitution A)}
    (hFfin : F.Finite) (hflf : IsFixedLetterFreeSemigroup (Subsemigroup.closure F)) (a : A) :
    IsStronglySemigroupInvariant (Subsemigroup.closure F)
      (infForwardLimitSetOf (Subsemigroup.closure F) {a}) := by
  let S := Subsemigroup.closure F
  rw [isStronglySemigroupInvariant_iff]
  apply Subset.antisymm
  · rintro _ ⟨g, hg, x, hx, rfl⟩
    exact isSemigroupInvariant_infForwardLimitSetOf S {a} g hg x hx
  · intro y hy
    rcases mem_infForwardLimitSetOf_singleton_iff_exists_tendsto.mp hy with ⟨seq, hseq, hlim⟩
    choose w hw_eq using fun n ↦ mem_closure_iff_exists_evalSubstWord.mp (hseq n)
    have hw_lim : Tendsto (fun n ↦ (evalSubstWord F (w n)).actExt (.ofLetter a))
        atTop (𝓝 (.infinite y)) := by simpa only [hw_eq] using hlim
    have hw_len : Tendsto (fun n ↦ (w n).length) atTop atTop :=
      tendsto_word_length_of_tendsto_actExt hFfin hw_lim
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hw_len.eventually_ge_atTop 2)
    have hsplit : ∀ k : ℕ, ∃ u v : FreeSemigroup F,
        u.length = 1 ∧ w (k + N) = u * v := fun k ↦
      Combinatorics.exists_eq_mul_of_lt_length zero_lt_one (hN (k + N) (Nat.le_add_left N k))
    choose u v hu_len huv_eq using hsplit
    let gSeq : ℕ → F := fun k ↦ (u k).head
    have hu_eq : ∀ k : ℕ, u k = .of (gSeq k) := fun k ↦ word_eq_of_head_of_length_one (hu_len k)
    have hv_len : Tendsto (fun k ↦ (v k).length) atTop atTop :=
      tendsto_atTop.mpr fun K ↦ by
        filter_upwards [(hw_len.comp (tendsto_add_atTop_nat N)).eventually_ge_atTop (K + 1)]
          with k hk
        dsimp only [Function.comp_apply] at hk
        have hmul := congrArg FreeSemigroup.length (huv_eq k)
        rw [FreeSemigroup.length_mul, hu_len k] at hmul; omega
    have _ : Finite F := hFfin.to_subtype
    obtain ⟨g₀, hg₀_inf⟩ := Finite.exists_infinite_fiber gSeq
    have hg₀_set : (gSeq ⁻¹' {g₀}).Infinite := Set.infinite_coe_iff.mp hg₀_inf
    let ψ : ℕ → ℕ := Nat.rec hg₀_set.nonempty.some fun _ prev ↦
      (hg₀_set.sdiff (Set.finite_Iic prev)).nonempty.some
    have hψ_mem : ∀ m : ℕ, gSeq (ψ m) = g₀ := fun m ↦ by
      cases m with
      | zero => exact hg₀_set.nonempty.some_mem
      | succ m => exact ((hg₀_set.sdiff (Set.finite_Iic (ψ m))).nonempty.some_mem).1
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦
      Nat.lt_of_not_ge ((hg₀_set.sdiff (Set.finite_Iic (ψ m))).nonempty.some_mem).2
    have hv_img_len : Tendsto (fun m ↦ (evalSubstWord F (v (ψ m)) (.of a)).length) atTop atTop :=
      hflf.tendsto_length_evalSubstWord_atTop hFfin (a := fun _ ↦ a)
        (hv_len.comp hψ_mono.tendsto_atTop)
    obtain ⟨x, φ, hφ_mono, hx_mem, hφ_lim⟩ :=
      exists_subseq_tendsto_infinite_mem (S := S) (mem_singleton a)
        (fun m ↦ evalSubstWord_mem_closure F (v (ψ m))) hv_img_len
    have hgx_lim : Tendsto (fun j ↦ (evalSubstWord F (w (ψ (φ j) + N))).actExt (.ofLetter a))
        atTop (𝓝 (.infinite (g₀.1.actInf x))) := by
      have hcont := (g₀.1.continuous_actExt.tendsto (.infinite x)).comp hφ_lim
      refine hcont.congr fun j ↦ ?_
      dsimp only [Function.comp_apply]
      rw [huv_eq (ψ (φ j)), hu_eq (ψ (φ j)), hψ_mem (φ j), map_mul, evalSubstWord_of,
        Substitution.actExt_mul]
    have hy_sub : Tendsto (fun j ↦ (evalSubstWord F (w (ψ (φ j) + N))).actExt (.ofLetter a))
        atTop (𝓝 (.infinite y)) :=
      (hw_lim.comp (tendsto_add_atTop_nat N)).comp
        (hψ_mono.tendsto_atTop.comp hφ_mono.tendsto_atTop)
    have hgy : g₀.1.actInf x = y :=
      Combinatorics.WordExt.infinite.inj (tendsto_nhds_unique hgx_lim hy_sub)
    exact mem_semigroupInfOrbit.mpr ⟨g₀.1, Subsemigroup.subset_closure g₀.2, x, hx_mem, hgy⟩

/-- Over a finite alphabet `A`, every forward limit set `infForwardLimitSetOf (Subsemigroup.closure
F) B` of a finitely generated fixed-letter-free substitution semigroup is strongly
semigroup-invariant. -/
theorem isStronglySemigroupInvariant_infForwardLimitSetOf {F : Set (Substitution A)}
    (hFfin : F.Finite) (hflf : IsFixedLetterFreeSemigroup (Subsemigroup.closure F)) (B : Set A) :
    IsStronglySemigroupInvariant (Subsemigroup.closure F)
      (infForwardLimitSetOf (Subsemigroup.closure F) B) := by
  let S := Subsemigroup.closure F
  rw [isStronglySemigroupInvariant_iff]
  apply Subset.antisymm
  · rintro _ ⟨g, hg, x, hx, rfl⟩
    exact isSemigroupInvariant_infForwardLimitSetOf S B g hg x hx
  · intro y hy
    rw [infForwardLimitSetOf_eq_biUnion] at hy
    rcases mem_iUnion₂.mp hy with ⟨a, ha, hya⟩
    have hstr := isStronglySemigroupInvariant_iff.mp
      (isStronglySemigroupInvariant_infForwardLimitSetOf_singleton hFfin hflf a)
    rw [← hstr] at hya
    rcases mem_semigroupInfOrbit.mp hya with ⟨g, hg, x, hx, rfl⟩
    exact mem_semigroupInfOrbit.mpr
      ⟨g, hg, x, infForwardLimitSetOf_mono S (singleton_subset_iff.mpr ha) hx, rfl⟩

/-- Over a finite alphabet `A`, the full infinite-word forward limit set of a finitely generated
fixed-letter-free substitution semigroup is strongly semigroup-invariant. -/
theorem isStronglySemigroupInvariant_infForwardLimitSet {F : Set (Substitution A)}
    (hFfin : F.Finite) (hflf : IsFixedLetterFreeSemigroup (Subsemigroup.closure F)) :
    IsStronglySemigroupInvariant (Subsemigroup.closure F)
      (infForwardLimitSet (Subsemigroup.closure F)) := by
  rw [infForwardLimitSet_eq_univ]
  exact isStronglySemigroupInvariant_infForwardLimitSetOf hFfin hflf univ

/-- Any point `x` admitting an infinite backward orbit `(xSeq n)` inside `X` under substitutions
`(f n)` in a finitely generated fixed-letter-free semigroup belongs to `Λ(firstLettersInf X)`. -/
theorem mem_infForwardLimitSetOf_firstLetters_of_backward_orbit {F : Set (Substitution A)}
    (hFfin : F.Finite) (hflf : IsFixedLetterFreeSemigroup (Subsemigroup.closure F))
    {X : Set (ℕ → A)} {x : ℕ → A} {f : ℕ → Substitution A}
    (hf : ∀ n, f n ∈ Subsemigroup.closure F) {xSeq : ℕ → ℕ → A} (hx0 : xSeq 0 = x)
    (hxX : ∀ n, xSeq n ∈ X) (hstep : ∀ n, xSeq n = (f n).actInf (xSeq (n + 1))) :
    x ∈ infForwardLimitSetOf (Subsemigroup.closure F) (firstLettersInf X) := by
  let S := Subsemigroup.closure F
  choose u hu_eq using fun n ↦ mem_closure_iff_exists_evalSubstWord.mp (hf n)
  let U : ℕ → FreeSemigroup F := Nat.rec (u 0) fun n prev ↦ prev * u (n + 1)
  have hU_len : ∀ n : ℕ, n + 1 ≤ (U n).length := fun n ↦ by
    induction n with
    | zero => change 1 ≤ (u 0).length; simpa using (1 : Substitution F).one_le_length_apply (u 0)
    | succ n ih =>
      change (U n * u (n + 1)).length ≥ _
      rw [FreeSemigroup.length_mul]
      have h1 : 1 ≤ (u (n + 1)).length := by
        simpa using (1 : Substitution F).one_le_length_apply (u (n + 1))
      omega
  have hU_act : ∀ n : ℕ, (evalSubstWord F (U n)).actInf (xSeq (n + 1)) = x := fun n ↦ by
    induction n with
    | zero =>
      change (evalSubstWord F (u 0)).actInf (xSeq 1) = x
      rw [hu_eq 0, ← hstep 0, hx0]
    | succ n ih =>
      change (evalSubstWord F (U n * u (n + 1))).actInf (xSeq (n + 2)) = x
      rw [map_mul, hu_eq (n + 1), Substitution.actInf_mul, ← hstep (n + 1), ih]
  let a : ℕ → A := fun n ↦ xSeq (n + 1) 0
  have hlen : Tendsto (fun n ↦ (evalSubstWord F (U n) (.of (a n))).length) atTop atTop :=
    hflf.tendsto_length_evalSubstWord_atTop hFfin
      (tendsto_atTop.mpr fun K ↦ eventually_atTop.mpr ⟨K, fun n hn ↦ by have := hU_len n; omega⟩)
  have hconst_lim : Tendsto (fun n ↦ (evalSubstWord F (U n)).actExt (.infinite (xSeq (n + 1))))
      atTop (𝓝 (.infinite x)) := by
    simp_rw [Combinatorics.Substitution.actExt_infinite, hU_act]
    exact tendsto_const_nhds
  have ha_lim : Tendsto (fun n ↦ (evalSubstWord F (U n)).actExt (.ofLetter (a n)))
      atTop (𝓝 (.infinite x)) :=
    tendsto_actExt_of_firstLetter_eq (xSeq := fun n ↦ .infinite (xSeq (n + 1)))
      (ySeq := fun n ↦ .ofLetter (a n)) (fun _ ↦ rfl) hconst_lim (by simpa using hlen)
  refine mem_infForwardLimitSetOf_iff_mem_closure.mpr (mem_closure_of_tendsto ha_lim ?_)
  exact Eventually.of_forall fun n ↦
    mem_letterOrbit.mpr ⟨evalSubstWord F (U n), evalSubstWord_mem_closure F _, a n,
      ⟨xSeq (n + 1), hxX (n + 1), rfl⟩, rfl⟩

/-- Over a finite alphabet `A`, an infinite word `x` lies in the forward limit set of a finitely
generated fixed-letter-free substitution semigroup `S = Subsemigroup.closure F` if and only if `x`
admits an infinite backward orbit under `S`. -/
theorem mem_infForwardLimitSet_iff_exists_backward_orbit {F : Set (Substitution A)}
    (hFfin : F.Finite) (hflf : IsFixedLetterFreeSemigroup (Subsemigroup.closure F))
    {x : ℕ → A} :
    x ∈ infForwardLimitSet (Subsemigroup.closure F) ↔
      ∃ (f : ℕ → Substitution A) (xSeq : ℕ → ℕ → A),
        (∀ n, f n ∈ Subsemigroup.closure F) ∧ xSeq 0 = x ∧
        ∀ n, xSeq n = (f n).actInf (xSeq (n + 1)) := by
  constructor
  · intro hx
    obtain ⟨f, xSeq, hf, hx0, _, hstep⟩ :=
      exists_backward_orbit_of_isStronglySemigroupInvariant
        (isStronglySemigroupInvariant_infForwardLimitSet hFfin hflf) hx
    exact ⟨f, xSeq, hf, hx0, hstep⟩
  · rintro ⟨f, xSeq, hf, hx0, hstep⟩
    have hmem := mem_infForwardLimitSetOf_firstLetters_of_backward_orbit hFfin hflf hf hx0
      (X := univ) (fun _ ↦ mem_univ _) hstep
    rw [infForwardLimitSet_eq_univ]
    exact infForwardLimitSetOf_mono _ (subset_univ _) hmem

end StrongInvarianceFiniteAlphabet

section ClosedInvariantCharacterization

/-- Over a discrete alphabet `A`, every closed `S`-invariant subset `X ⊆ (ℕ → A)` contains
`infForwardLimitSetOf S (firstLettersInf X)`. -/
theorem infForwardLimitSetOf_firstLetters_subset {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] {S : Subsemigroup (Substitution A)} {X : Set (ℕ → A)}
    (hXcl : IsClosed X) (hXinv : IsSemigroupInvariant S X) :
    infForwardLimitSetOf S (firstLettersInf X) ⊆ X := by
  intro y hy
  obtain ⟨u, hu_mem, hu_lim⟩ :=
    mem_closure_iff_seq_limit.mp (mem_infForwardLimitSetOf_iff_mem_closure.mp hy)
  choose Fseq hFseq a ha hu_eq using fun n ↦ mem_letterOrbit.mp (hu_mem n)
  choose z hzX hz0 using fun n ↦ mem_firstLettersInf.mp (ha n)
  have ha_lim : Tendsto (fun n ↦ (Fseq n).actExt (.ofLetter (a n))) atTop (𝓝 (.infinite y)) := by
    simpa only [hu_eq] using hu_lim
  have hlen : Tendsto (fun n ↦ (Fseq n (.of (a n))).length) atTop atTop :=
    WordExt.tendsto_length_atTop_of_tendsto_infinite ha_lim
  have hz_lim_ext : Tendsto (fun n ↦ (Fseq n).actExt (.infinite (z n)))
      atTop (𝓝 (.infinite y)) :=
    tendsto_actExt_of_firstLetter_eq (xSeq := fun n ↦ .ofLetter (a n))
      (ySeq := fun n ↦ .infinite (z n)) (fun n ↦ by simp [hz0 n]) ha_lim (by simpa using hlen)
  have hz_lim : Tendsto (fun n ↦ (Fseq n).actInf (z n)) atTop (𝓝 y) :=
    WordExt.tendsto_infinite_iff.mp
      (by simpa only [Combinatorics.Substitution.actExt_infinite] using hz_lim_ext)
  exact hXcl.mem_of_tendsto hz_lim (Eventually.of_forall fun n ↦ hXinv (Fseq n) (hFseq n) _ (hzX n))

variable {A : Type*} [Finite A] [TopologicalSpace A] [DiscreteTopology A]

/-- Over a finite discrete alphabet `A`, for a finitely generated fixed-letter-free substitution
semigroup `S = Subsemigroup.closure F`, a subset `X ⊆ (ℕ → A)` is closed and strongly
`S`-invariant if and only if `X = infForwardLimitSetOf S (firstLettersInf X)`. -/
theorem isClosed_and_isStronglySemigroupInvariant_iff_eq_firstLetters {F : Set (Substitution A)}
    (hFfin : F.Finite) (hflf : IsFixedLetterFreeSemigroup (Subsemigroup.closure F))
    {X : Set (ℕ → A)} :
    IsClosed X ∧ IsStronglySemigroupInvariant (Subsemigroup.closure F) X ↔
      X = infForwardLimitSetOf (Subsemigroup.closure F) (firstLettersInf X) := by
  let S := Subsemigroup.closure F
  constructor
  · rintro ⟨hXcl, hXstr⟩
    apply Subset.antisymm
    · intro x hx
      obtain ⟨f, xSeq, hf, hx0, hxX, hstep⟩ :=
        exists_backward_orbit_of_isStronglySemigroupInvariant hXstr hx
      exact mem_infForwardLimitSetOf_firstLetters_of_backward_orbit hFfin hflf hf hx0 hxX hstep
    · exact infForwardLimitSetOf_firstLetters_subset hXcl hXstr.isSemigroupInvariant
  · intro hX
    rw [hX]
    exact ⟨isClosed_infForwardLimitSetOf S _,
      isStronglySemigroupInvariant_infForwardLimitSetOf hFfin hflf _⟩

/-- Over a finite discrete alphabet `A`, for a finitely generated fixed-letter-free substitution
semigroup `S = Subsemigroup.closure F`, a subset `X ⊆ (ℕ → A)` is closed and strongly
`S`-invariant if and only if `X` is the forward limit set `infForwardLimitSetOf S B` of some
subset `B ⊆ A`. -/
theorem isClosed_and_isStronglySemigroupInvariant_iff_exists {F : Set (Substitution A)}
    (hFfin : F.Finite) (hflf : IsFixedLetterFreeSemigroup (Subsemigroup.closure F))
    {X : Set (ℕ → A)} :
    IsClosed X ∧ IsStronglySemigroupInvariant (Subsemigroup.closure F) X ↔
      ∃ B : Set A, X = infForwardLimitSetOf (Subsemigroup.closure F) B := by
  constructor
  · intro h
    exact ⟨firstLettersInf X,
      (isClosed_and_isStronglySemigroupInvariant_iff_eq_firstLetters hFfin hflf).mp h⟩
  · rintro ⟨B, rfl⟩
    exact ⟨isClosed_infForwardLimitSetOf _ _,
      isStronglySemigroupInvariant_infForwardLimitSetOf hFfin hflf B⟩

/-- Over a finite discrete alphabet `A`, every closed and strongly semigroup-invariant subset of
`ℕ → A` for a finitely generated fixed-letter-free substitution semigroup is contained in the full
forward limit set. -/
theorem subset_infForwardLimitSet_of_isClosed_of_isStronglySemigroupInvariant
    {F : Set (Substitution A)} (hFfin : F.Finite)
    (hflf : IsFixedLetterFreeSemigroup (Subsemigroup.closure F)) {X : Set (ℕ → A)}
    (hXcl : IsClosed X) (hXstr : IsStronglySemigroupInvariant (Subsemigroup.closure F) X) :
    X ⊆ infForwardLimitSet (Subsemigroup.closure F) := by
  obtain ⟨B, rfl⟩ :=
    (isClosed_and_isStronglySemigroupInvariant_iff_exists hFfin hflf).mp ⟨hXcl, hXstr⟩
  rw [infForwardLimitSet_eq_univ]
  exact infForwardLimitSetOf_mono _ (subset_univ B)

/-- Over a finite discrete alphabet `A`, for a nonempty finite generating set `F` whose generated
semigroup `S = Subsemigroup.closure F` is fixed-letter-free, a subset `X ⊆ (ℕ → A)` is minimal
closed and `S`-invariant if and only if `X` is the forward limit set of a terminal strongly
connected component of `G_F`. -/
theorem isMinimalClosedSemigroupInvariant_iff_exists_terminalSCC {F : Set (Substitution A)}
    (hFfin : F.Finite) (hFne : F.Nonempty)
    (hflf : IsFixedLetterFreeSemigroup (Subsemigroup.closure F)) {X : Set (ℕ → A)} :
    IsMinimalClosedSemigroupInvariant (Subsemigroup.closure F) X ↔
      ∃ T : Set A, IsTerminalFirstLetterSCC F T ∧
        X = infForwardLimitSetOf (Subsemigroup.closure F) T := by
  let S := Subsemigroup.closure F
  constructor
  · rintro ⟨hXne, hXcl, hXinv, hXmin⟩
    rcases hXne with ⟨x₀, hx₀⟩
    set a : A := x₀ 0
    have ha_ne : (infForwardLimitSetOf S {a}).Nonempty :=
      hflf.nonempty_infForwardLimitSetOf hFfin hFne (singleton_nonempty a)
    have ha_sub : infForwardLimitSetOf S {a} ⊆ X :=
      (infForwardLimitSetOf_mono S (singleton_subset_iff.mpr (mem_firstLettersInf.mpr
        ⟨x₀, hx₀, rfl⟩))).trans (infForwardLimitSetOf_firstLetters_subset hXcl hXinv)
    have hXa : X = infForwardLimitSetOf S {a} :=
      (hXmin _ ha_ne (isClosed_infForwardLimitSetOf S {a})
        (isSemigroupInvariant_infForwardLimitSetOf S {a}) ha_sub).symm
    obtain ⟨a', ha', f, hf, hfa⟩ :=
      exists_firstLetter_eq_of_mem_infForwardLimitSetOf (hXa ▸ hx₀)
    obtain rfl : a' = a := mem_singleton_iff.mp ha'
    have ha_walk : HasFirstLetterWalk F a a :=
      hasFirstLetterWalk_iff_exists_mem_closure.mpr ⟨f, hf, hfa⟩
    have ha_rec : a ∈ firstLetterRecurrentVertices F :=
      mem_firstLetterRecurrentVertices.mpr ha_walk
    let T : Set A := {b ∈ firstLetterRecurrentVertices F | FirstLetterStronglyConnected F a b}
    have hT_scc : IsFirstLetterSCC F T := ⟨a, ha_rec, rfl⟩
    have haT : a ∈ T := ⟨ha_rec, ha_walk, ha_walk⟩
    have hT_term : IsTerminalFirstLetterSCC F T := by
      refine isTerminalFirstLetterSCC_iff_closure.mpr ⟨hT_scc, fun c hc g hg ↦ ?_⟩
      set b : A := g.firstLetter c
      have hab : HasFirstLetterWalk F a b :=
        hc.2.1.trans (hasFirstLetterWalk_iff_exists_mem_closure.mpr ⟨g, hg, rfl⟩)
      have hb_sub : infForwardLimitSetOf S {b} ⊆ X :=
        hXa ▸ infForwardLimitSetOf_singleton_subset_of_walk hab
      have hb_ne : (infForwardLimitSetOf S {b}).Nonempty :=
        hflf.nonempty_infForwardLimitSetOf hFfin hFne (singleton_nonempty b)
      have hXb : infForwardLimitSetOf S {b} = X :=
        hXmin _ hb_ne (isClosed_infForwardLimitSetOf S {b})
          (isSemigroupInvariant_infForwardLimitSetOf S {b}) hb_sub
      obtain ⟨b', hb', h, hh, hhb⟩ :=
        exists_firstLetter_eq_of_mem_infForwardLimitSetOf (hXb.symm ▸ hx₀)
      obtain rfl : b' = b := mem_singleton_iff.mp hb'
      have hba : HasFirstLetterWalk F b a :=
        hasFirstLetterWalk_iff_exists_mem_closure.mpr ⟨h, hh, hhb⟩
      exact ⟨mem_firstLetterRecurrentVertices.mpr (hba.trans hab), hab, hba⟩
    exact ⟨T, hT_term,
      hXa.trans (infForwardLimitSetOf_eq_singleton_of_isFirstLetterSCC hT_scc haT).symm⟩
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨hT_scc, hT_closed⟩ := isTerminalFirstLetterSCC_iff_closure.mp hT
    have hT_ne : T.Nonempty := by
      rcases isFirstLetterSCC_iff.mp hT_scc with ⟨a₀, ha₀, rfl⟩
      have ha₀_walk : HasFirstLetterWalk F a₀ a₀ := mem_firstLetterRecurrentVertices.mp ha₀
      exact ⟨a₀, ha₀, ha₀_walk, ha₀_walk⟩
    refine ⟨hflf.nonempty_infForwardLimitSetOf hFfin hFne hT_ne,
      isClosed_infForwardLimitSetOf S T, isSemigroupInvariant_infForwardLimitSetOf S T,
      fun Y hYne hYcl hYinv hYsub ↦ Subset.antisymm hYsub ?_⟩
    rcases hYne with ⟨y₀, hy₀⟩
    obtain ⟨b, hbT, g, hg, hgb⟩ :=
      exists_firstLetter_eq_of_mem_infForwardLimitSetOf (hYsub hy₀)
    have hy₀_mem_T : y₀ 0 ∈ T := hgb ▸ hT_closed b hbT g hg
    calc
      infForwardLimitSetOf S T = infForwardLimitSetOf S {y₀ 0} :=
        infForwardLimitSetOf_eq_singleton_of_isFirstLetterSCC hT_scc hy₀_mem_T
      _ ⊆ infForwardLimitSetOf S (firstLettersInf Y) :=
        infForwardLimitSetOf_mono S (singleton_subset_iff.mpr (mem_firstLettersInf.mpr
          ⟨y₀, hy₀, rfl⟩))
      _ ⊆ Y := infForwardLimitSetOf_firstLetters_subset hYcl hYinv

end ClosedInvariantCharacterization

/-! ### 3. Concrete Five-Letter First-Letter Graph Benchmark -/

section ConcreteBenchmark

/-- First generator `f` (`a ↦ ea, b ↦ de, c ↦ ce, d ↦ da, e ↦ eb`) of the five-letter benchmark
substitution semigroup on `Fin 5` (`0 = a, 1 = b, 2 = c, 3 = d, 4 = e`). -/
@[expose] def figCF : Substitution (Fin 5) :=
  Substitution.ofLetterMap fun
    | 0 => .of 4 * .of 0 | 1 => .of 3 * .of 4 | 2 => .of 2 * .of 4
    | 3 => .of 3 * .of 0 | 4 => .of 4 * .of 1

theorem figCF_def :
    figCF = Substitution.ofLetterMap fun
      | 0 => .of 4 * .of 0 | 1 => .of 3 * .of 4 | 2 => .of 2 * .of 4
      | 3 => .of 3 * .of 0 | 4 => .of 4 * .of 1 := rfl

/-- Second generator `g` (`a ↦ bc, b ↦ bd, c ↦ ce, d ↦ db, e ↦ ec`) of the five-letter benchmark
substitution semigroup on `Fin 5` (`0 = a, 1 = b, 2 = c, 3 = d, 4 = e`). -/
@[expose] def figCG : Substitution (Fin 5) :=
  Substitution.ofLetterMap fun
    | 0 => .of 1 * .of 2 | 1 => .of 1 * .of 3 | 2 => .of 2 * .of 4
    | 3 => .of 3 * .of 1 | 4 => .of 4 * .of 2

theorem figCG_def :
    figCG = Substitution.ofLetterMap fun
      | 0 => .of 1 * .of 2 | 1 => .of 1 * .of 3 | 2 => .of 2 * .of 4
      | 3 => .of 3 * .of 1 | 4 => .of 4 * .of 2 := rfl

/-- Third generator `h` (`a ↦ ca, b ↦ cb, c ↦ cc, d ↦ ed, e ↦ dc`) of the five-letter benchmark
substitution semigroup on `Fin 5` (`0 = a, 1 = b, 2 = c, 3 = d, 4 = e`). -/
@[expose] def figCH : Substitution (Fin 5) :=
  Substitution.ofLetterMap fun
    | 0 => .of 2 * .of 0 | 1 => .of 2 * .of 1 | 2 => .of 2 * .of 2
    | 3 => .of 4 * .of 3 | 4 => .of 3 * .of 2

theorem figCH_def :
    figCH = Substitution.ofLetterMap fun
      | 0 => .of 2 * .of 0 | 1 => .of 2 * .of 1 | 2 => .of 2 * .of 2
      | 3 => .of 4 * .of 3 | 4 => .of 3 * .of 2 := rfl

private lemma figCF_mem_closure : figCF ∈ Subsemigroup.closure {figCF, figCG, figCH} :=
  Subsemigroup.subset_closure (.inl rfl)
private lemma figCG_mem_closure : figCG ∈ Subsemigroup.closure {figCF, figCG, figCH} :=
  Subsemigroup.subset_closure (.inr (.inl rfl))
private lemma figCH_mem_closure : figCH ∈ Subsemigroup.closure {figCF, figCG, figCH} :=
  Subsemigroup.subset_closure (.inr (.inr rfl))

private lemma figC_firstLetter_ne_zero {k : Substitution (Fin 5)}
    (hk : k ∈ Subsemigroup.closure {figCF, figCG, figCH}) (x : Fin 5) : k.firstLetter x ≠ 0 :=
  Subsemigroup.closure_induction
    (fun f hf y ↦ by
      rcases hf with rfl | rfl | rfl <;>
        exact match y with | 0 | 1 | 2 | 3 | 4 => nofun)
    (fun f₁ f₂ _ _ ih₁ _ y ↦ by rw [Substitution.firstLetter_mul]; exact ih₁ (f₂.firstLetter y))
    hk x

private lemma figC_firstLetter_two {k : Substitution (Fin 5)}
    (hk : k ∈ Subsemigroup.closure {figCF, figCG, figCH}) : k.firstLetter 2 = 2 :=
  Subsemigroup.closure_induction (fun _ hf ↦ by rcases hf with rfl | rfl | rfl <;> rfl)
    (fun _ _ _ _ ih₁ ih₂ ↦ by rw [Substitution.firstLetter_mul, ih₂, ih₁]) hk

private lemma figC_firstLetter_mem_three_four {k : Substitution (Fin 5)}
    (hk : k ∈ Subsemigroup.closure {figCF, figCG, figCH}) :
    ∀ x : Fin 5, x ∈ ({3, 4} : Set (Fin 5)) → k.firstLetter x ∈ ({3, 4} : Set (Fin 5)) :=
  Subsemigroup.closure_induction
    (fun f hf y hy ↦ by
      rcases hf with rfl | rfl | rfl <;> rcases hy with rfl | rfl <;> decide)
    (fun _ _ _ _ ih₁ ih₂ y hy ↦ by rw [Substitution.firstLetter_mul]; exact ih₁ _ (ih₂ y hy)) hk

/-- Recurrent vertices `A₀ = {1, 2, 3, 4}` (`{b, c, d, e}`) of the first-letter graph of
`{figCF, figCG, figCH}`. -/
theorem firstLetterRecurrentVertices_figC :
    firstLetterRecurrentVertices {figCF, figCG, figCH} = {1, 2, 3, 4} := by
  ext x
  rw [mem_firstLetterRecurrentVertices, hasFirstLetterWalk_iff_exists_mem_closure]
  match x with
  | 0 =>
    simp only [mem_insert_iff, mem_singleton_iff, Fin.reduceEq, or_self, iff_false, not_exists,
      not_and]
    exact fun g hg ↦ figC_firstLetter_ne_zero hg 0
  | 1 => simp only [mem_insert_iff, true_or, iff_true]; exact ⟨figCG, figCG_mem_closure, rfl⟩
  | 2 => simp only [mem_insert_iff, Fin.reduceEq, true_or, or_true, iff_true]
         exact ⟨figCF, figCF_mem_closure, rfl⟩
  | 3 => simp only [mem_insert_iff, Fin.reduceEq, true_or, or_true, iff_true]
         exact ⟨figCF, figCF_mem_closure, rfl⟩
  | 4 => simp only [mem_insert_iff, mem_singleton_iff, or_true, iff_true]
         exact ⟨figCF, figCF_mem_closure, rfl⟩

private lemma figC_scc_of_one :
    {b ∈ firstLetterRecurrentVertices {figCF, figCG, figCH} |
      FirstLetterStronglyConnected {figCF, figCG, figCH} 1 b} = {1} := by
  ext b
  rw [mem_ofPred_eq, firstLetterRecurrentVertices_figC, firstLetterStronglyConnected_iff,
    hasFirstLetterWalk_iff_exists_mem_closure, hasFirstLetterWalk_iff_exists_mem_closure]
  constructor
  · rintro ⟨hb_rec, -, g, hg, hgb⟩
    rcases hb_rec with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd (hgb.symm.trans (figC_firstLetter_two hg)) (by decide)
    · rcases figC_firstLetter_mem_three_four hg 3 (.inl rfl) with h3 | h3 <;>
        rw [h3] at hgb <;> exact absurd hgb (by decide)
    · rcases figC_firstLetter_mem_three_four hg 4 (.inr rfl) with h4 | h4 <;>
        rw [h4] at hgb <;> exact absurd hgb (by decide)
  · rintro rfl
    exact ⟨by simp, ⟨figCG, figCG_mem_closure, rfl⟩, ⟨figCG, figCG_mem_closure, rfl⟩⟩

private lemma figC_scc_of_two :
    {b ∈ firstLetterRecurrentVertices {figCF, figCG, figCH} |
      FirstLetterStronglyConnected {figCF, figCG, figCH} 2 b} = {2} := by
  ext b
  rw [mem_ofPred_eq, firstLetterRecurrentVertices_figC, firstLetterStronglyConnected_iff,
    hasFirstLetterWalk_iff_exists_mem_closure, hasFirstLetterWalk_iff_exists_mem_closure]
  constructor
  · rintro ⟨-, ⟨g, hg, hgb⟩, -⟩
    exact mem_singleton_iff.mpr (hgb.symm.trans (figC_firstLetter_two hg))
  · rintro rfl
    exact ⟨by simp, ⟨figCF, figCF_mem_closure, rfl⟩, ⟨figCF, figCF_mem_closure, rfl⟩⟩

private lemma figC_scc_of_three :
    {b ∈ firstLetterRecurrentVertices {figCF, figCG, figCH} |
      FirstLetterStronglyConnected {figCF, figCG, figCH} 3 b} = {3, 4} := by
  ext b
  rw [mem_ofPred_eq, firstLetterRecurrentVertices_figC, firstLetterStronglyConnected_iff,
    hasFirstLetterWalk_iff_exists_mem_closure, hasFirstLetterWalk_iff_exists_mem_closure]
  constructor
  · rintro ⟨-, ⟨g, hg, rfl⟩, -⟩
    exact figC_firstLetter_mem_three_four hg 3 (.inl rfl)
  · rintro (rfl | rfl)
    · exact ⟨by simp, ⟨figCF, figCF_mem_closure, rfl⟩, ⟨figCF, figCF_mem_closure, rfl⟩⟩
    · exact ⟨by simp, ⟨figCH, figCH_mem_closure, rfl⟩, ⟨figCH, figCH_mem_closure, rfl⟩⟩

private lemma figC_scc_of_four :
    {b ∈ firstLetterRecurrentVertices {figCF, figCG, figCH} |
      FirstLetterStronglyConnected {figCF, figCG, figCH} 4 b} = {3, 4} := by
  have h34 : FirstLetterStronglyConnected {figCF, figCG, figCH} 3 4 :=
    ⟨hasFirstLetterWalk_iff_exists_mem_closure.mpr ⟨figCH, figCH_mem_closure, rfl⟩,
      hasFirstLetterWalk_iff_exists_mem_closure.mpr ⟨figCH, figCH_mem_closure, rfl⟩⟩
  rw [← figC_scc_of_three]; ext b
  exact and_congr_right fun _ ↦ ⟨firstLetterStronglyConnected_trans h34,
    firstLetterStronglyConnected_trans (firstLetterStronglyConnected_symm h34)⟩

/-- Strongly connected components of the first-letter graph of `{figCF, figCG, figCH}` are
precisely `{1}` (`{b}`), `{2}` (`{c}`), and `{3, 4}` (`{d, e}`). -/
theorem isFirstLetterSCC_figC_iff {C : Set (Fin 5)} :
    IsFirstLetterSCC {figCF, figCG, figCH} C ↔ C = {1} ∨ C = {2} ∨ C = {3, 4} := by
  rw [isFirstLetterSCC_iff]
  constructor
  · rintro ⟨a, ha_rec, rfl⟩
    have ha_set : a ∈ ({1, 2, 3, 4} : Set (Fin 5)) := by rwa [← firstLetterRecurrentVertices_figC]
    rcases ha_set with rfl | rfl | rfl | rfl
    · exact .inl figC_scc_of_one
    · exact .inr (.inl figC_scc_of_two)
    · exact .inr (.inr figC_scc_of_three)
    · exact .inr (.inr figC_scc_of_four)
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by rw [firstLetterRecurrentVertices_figC]; simp, figC_scc_of_one.symm⟩
    · exact ⟨2, by rw [firstLetterRecurrentVertices_figC]; simp, figC_scc_of_two.symm⟩
    · exact ⟨3, by rw [firstLetterRecurrentVertices_figC]; simp, figC_scc_of_three.symm⟩

/-- Terminal strongly connected components of `{figCF, figCG, figCH}` are precisely `{2}` (`{c}`)
and `{3, 4}` (`{d, e}`). -/
theorem isTerminalFirstLetterSCC_figC_iff {T : Set (Fin 5)} :
    IsTerminalFirstLetterSCC {figCF, figCG, figCH} T ↔ T = {2} ∨ T = {3, 4} := by
  rw [isTerminalFirstLetterSCC_iff_closure]
  constructor
  · rintro ⟨hCscc, hclosed⟩
    rcases isFirstLetterSCC_figC_iff.mp hCscc with rfl | rfl | rfl
    · exact absurd (hclosed 1 (mem_singleton 1) figCH figCH_mem_closure) (by decide)
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨isFirstLetterSCC_figC_iff.mpr (.inr (.inl rfl)),
        fun _ ha g hg ↦ mem_singleton_iff.mpr (mem_singleton_iff.mp ha ▸ figC_firstLetter_two hg)⟩
    · exact ⟨isFirstLetterSCC_figC_iff.mpr (.inr (.inr rfl)),
        fun a ha _ hg ↦ figC_firstLetter_mem_three_four hg a ha⟩

/-- The semigroup generated by `{figCF, figCG, figCH}` is fixed-letter-free, providing a concrete
non-vacuity witness for `isMinimalClosedSemigroupInvariant_iff_exists_terminalSCC`. -/
theorem isFixedLetterFreeSemigroup_closure_figC :
    IsFixedLetterFreeSemigroup (Subsemigroup.closure {figCF, figCG, figCH}) := by
  have hlen_ge : ∀ g ∈ Subsemigroup.closure {figCF, figCG, figCH}, ∀ a : Fin 5,
      2 ≤ (g (.of a)).length := fun g hg ↦
    Subsemigroup.closure_induction
      (fun f hf a ↦ by
        rcases hf with rfl | rfl | rfl <;>
          exact match a with | 0 | 1 | 2 | 3 | 4 => Nat.le_refl 2)
      (fun f₁ f₂ _ _ _ ih₂ a ↦ by
        rw [Combinatorics.Substitution.mul_apply]
        exact (ih₂ a).trans (f₁.length_le_length_apply _))
      hg
  rw [isFixedLetterFreeSemigroup_iff]
  intro g hg a hga
  have h2 := hlen_ge g hg a
  rw [hga, FreeSemigroup.length_of] at h2
  omega

/-- Concrete non-vacuity witness for `IsMinimalClosedSemigroupInvariant`: over `Fin 5` with the
discrete topology, the forward limit set of `{2}` for `{figCF, figCG, figCH}` is a minimal
nonempty closed semigroup-invariant subset of `ℕ → Fin 5`. -/
theorem isMinimalClosedSemigroupInvariant_figC_two :
    let _ : TopologicalSpace (Fin 5) := ⊥
    IsMinimalClosedSemigroupInvariant (Subsemigroup.closure {figCF, figCG, figCH})
      (infForwardLimitSetOf (Subsemigroup.closure {figCF, figCG, figCH}) {2}) := by
  let _ : TopologicalSpace (Fin 5) := ⊥
  have _ : DiscreteTopology (Fin 5) := ⟨rfl⟩
  have hfin : ({figCF, figCG, figCH} : Set (Substitution (Fin 5))).Finite :=
    ((finite_singleton _).insert _).insert _
  exact (isMinimalClosedSemigroupInvariant_iff_exists_terminalSCC hfin ⟨figCF, .inl rfl⟩
    isFixedLetterFreeSemigroup_closure_figC).mpr
    ⟨{2}, isTerminalFirstLetterSCC_figC_iff.mpr (.inl rfl), rfl⟩

end ConcreteBenchmark

end Papers.arxiv_2305_00078
