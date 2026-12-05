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

public import Papers.arxiv_2305_00078.InvarianceAndComponents

/-!
# Hull of a Substitution Semigroup

Section 10 (`\label{secJ}`: shift continuity, Lemma 10.1 `\label{lemP}`, Lemma 10.2 `\label{lemQ}`,
Lemma 10.3 `\label{lemT}`, Corollary 10.4 `\label{corD}`, and Theorem 10.5 `\label{thmK}` together
with its binary permutative counterexample, sharp expansion repair, and non-vacuity witness) of
Ibai Aedo, Uwe Grimm, and Ian Short, *Forward limit sets of semigroups of substitutions*
(`arXiv:2305.00078v1`).
-/

public section

namespace Papers.arxiv_2305_00078

open Filter Function Set Topology

/-! ### 1. Shift Continuity, Closedness, and Shift Invariance of the Hull -/

section ShiftAndHullBasics

private lemma shift_one_iterate_apply {A : Type*} (k : ℕ) (x : ℕ → A) (n : ℕ) :
    (SymbolicDynamics.FullShift.shift 1)^[k] x n = x (k + n) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', SymbolicDynamics.FullShift.shift_apply, ih]
    congr 1; omega

private lemma continuous_shift_one {A : Type*} [TopologicalSpace A] :
    Continuous (SymbolicDynamics.FullShift.shift (A := A) (G := ℕ) 1) :=
  SymbolicDynamics.FullShift.continuous_shift 1

private lemma IsShiftInvariant.iterate_image_subset {A : Type*} {X : Set (ℕ → A)}
    (h : IsShiftInvariant X) (n : ℕ) : (SymbolicDynamics.FullShift.shift 1)^[n] '' X ⊆ X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ', image_comp]
    exact (image_mono ih).trans (isShiftInvariant_iff.mp h)

/-- For every letter `a : A`, the hull `semigroupHullOf S a` is closed in `ℕ → A`. -/
theorem isClosed_semigroupHullOf {A : Type*} [TopologicalSpace A]
    (S : Subsemigroup (Substitution A)) (a : A) : IsClosed (semigroupHullOf S a) :=
  isClosed_closure

/-- Over a finite alphabet `A`, the hull `semigroupHull S` is closed in `ℕ → A`. -/
theorem isClosed_semigroupHull {A : Type*} [Finite A] [TopologicalSpace A]
    (S : Subsemigroup (Substitution A)) : IsClosed (semigroupHull S) :=
  isClosed_iUnion_of_finite (isClosed_semigroupHullOf S)

/-- For every letter `a : A`, the hull `semigroupHullOf S a` is shift-invariant. -/
theorem isShiftInvariant_semigroupHullOf {A : Type*} [TopologicalSpace A]
    (S : Subsemigroup (Substitution A)) (a : A) : IsShiftInvariant (semigroupHullOf S a) := by
  rw [isShiftInvariant_iff, semigroupHullOf_def]
  refine (image_closure_subset_closure_image continuous_shift_one).trans (closure_mono ?_)
  rintro _ ⟨_, hmem, rfl⟩
  rcases mem_iUnion.mp hmem with ⟨n, x, hx, rfl⟩
  exact mem_iUnion.mpr ⟨n + 1, x, hx, Function.iterate_succ_apply' _ n x⟩

/-- The hull `semigroupHull S` is shift-invariant. -/
theorem isShiftInvariant_semigroupHull {A : Type*} [TopologicalSpace A]
    (S : Subsemigroup (Substitution A)) : IsShiftInvariant (semigroupHull S) := by
  rw [isShiftInvariant_iff, semigroupHull_def, image_iUnion]
  exact iUnion_mono fun a ↦ isShiftInvariant_iff.mp (isShiftInvariant_semigroupHullOf S a)

end ShiftAndHullBasics

/-! ### 2. Semigroup Invariance of the Hull (`\label{lemQ}`) -/

section SemigroupInvariance

/-- Over a discrete alphabet `A`, every letter hull `semigroupHullOf S a` is `S`-invariant. -/
theorem isSemigroupInvariant_semigroupHullOf {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (S : Subsemigroup (Substitution A)) (a : A) : IsSemigroupInvariant S (semigroupHullOf S a) := by
  rw [isSemigroupInvariant_iff]
  intro h hh
  suffices hsub : h.actInf '' semigroupHullOf S a ⊆ semigroupHullOf S a from
    fun x hx ↦ hsub (mem_image_of_mem _ hx)
  rw [semigroupHullOf_def]
  refine (image_closure_subset_closure_image h.continuous_actInf).trans (closure_mono ?_)
  rintro _ ⟨_, hmem, rfl⟩
  rcases mem_iUnion.mp hmem with ⟨k, y, hy, rfl⟩
  obtain ⟨ℓ, hℓ⟩ := h.exists_shift_iterate_actInf y k
  exact mem_iUnion.mpr ⟨ℓ, h.actInf y,
    isSemigroupInvariant_infForwardLimitSetOf S {a} h hh y hy, hℓ.symm⟩

/-- Over a discrete alphabet `A`, the hull `semigroupHull S` is `S`-invariant. -/
theorem isSemigroupInvariant_semigroupHull {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (S : Subsemigroup (Substitution A)) : IsSemigroupInvariant S (semigroupHull S) := by
  rw [isSemigroupInvariant_iff]
  intro h hh x hx
  rcases mem_semigroupHull.mp hx with ⟨a, hxa⟩
  exact mem_semigroupHull.mpr ⟨a, isSemigroupInvariant_semigroupHullOf S a h hh x hxa⟩

end SemigroupInvariance

/-! ### 3. Irreducible Hull Characterization and Sharp Theorem 10.5 Repair
(`\label{lemT}`–`\label{thmK}`) -/

section IrreducibleHull

private lemma infForwardLimitSetOf_mono {A : Type*} (S : Subsemigroup (Substitution A))
    {B₁ B₂ : Set A} (h : B₁ ⊆ B₂) : infForwardLimitSetOf S B₁ ⊆ infForwardLimitSetOf S B₂ := by
  intro x hx
  rw [mem_infForwardLimitSetOf_iff_mem_closure] at hx ⊢
  refine closure_mono (fun v hv ↦ ?_) hx
  rcases mem_letterOrbit.mp hv with ⟨s, hs, a, ha, rfl⟩
  exact mem_letterOrbit.mpr ⟨s, hs, a, h ha, rfl⟩

private lemma exists_shift_iterate_actInf_zero_eq {A : Type*} (f : Substitution A) (x : ℕ → A)
    {b : A} (hb : b ∈ wordToList (f (.of (x 0)))) :
    ∃ k : ℕ, ((SymbolicDynamics.FullShift.shift 1)^[k] (f.actInf x)) 0 = b := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
  have hx_eq : PiNat.prependWord [x 0] (fun j ↦ x (1 + j)) = x :=
    PiNat.prependWord_eq_self (w := [x 0]) (y := x) fun i hi ↦ by
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; rfl
  refine ⟨k, ?_⟩
  rw [shift_one_iterate_apply, Nat.add_zero]
  conv_lhs => rw [← hx_eq]
  rw [f.actInf_prependWord_of, PiNat.prependWord_apply_of_lt hk]

/-- Over a discrete alphabet `A`, if `S` is an irreducible substitution semigroup and `X ⊆ (ℕ → A)`
is nonempty, closed, `S`-invariant, and shift-invariant, then `semigroupHullOf S a ⊆ X` for every
`a : A`. -/
theorem semigroupHullOf_subset {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {S : Subsemigroup (Substitution A)} (hirr : IsIrreducibleSemigroup S) {X : Set (ℕ → A)}
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hXinv : IsSemigroupInvariant S X)
    (hXsh : IsShiftInvariant X) (a : A) :
    semigroupHullOf S a ⊆ X := by
  rcases hXne with ⟨x, hx⟩
  obtain ⟨h, hh, ha_mem⟩ := hirr (x 0) a
  obtain ⟨k, hy0⟩ := exists_shift_iterate_actInf_zero_eq h x ha_mem
  have hyX : (SymbolicDynamics.FullShift.shift 1)^[k] (h.actInf x) ∈ X :=
    hXsh.iterate_image_subset k (mem_image_of_mem _ (hXinv h hh x hx))
  have hlim_sub : infForwardLimitSetOf S {a} ⊆ X :=
    (infForwardLimitSetOf_mono S (singleton_subset_iff.mpr (mem_firstLettersInf.mpr
      ⟨_, hyX, hy0⟩))).trans (infForwardLimitSetOf_firstLetters_subset hXcl hXinv)
  rw [semigroupHullOf_def]
  exact closure_minimal
    (iUnion_subset fun n ↦ (image_mono hlim_sub).trans (hXsh.iterate_image_subset n)) hXcl

private lemma infForwardLimitSetOf_singleton_subset_semigroupHullOf {A : Type*}
    [TopologicalSpace A] (S : Subsemigroup (Substitution A)) (a : A) :
    infForwardLimitSetOf S {a} ⊆ semigroupHullOf S a := fun x hx ↦
  subset_closure (mem_iUnion.mpr ⟨0, x, hx, rfl⟩)

private lemma exists_subseq_tendsto_infinite_mem {A : Type*} [Finite A]
    {S : Subsemigroup (Substitution A)} {B : Set A} {b : A} (hb : b ∈ B)
    {seq : ℕ → Substitution A} (hseq : ∀ n, seq n ∈ S)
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

private lemma mem_wordToList_apply_of_mem {A : Type*} (g : Substitution A) {w : FreeSemigroup A}
    {b a : A} (hb : b ∈ wordToList w) (ha : a ∈ wordToList (g (.of b))) : a ∈ wordToList (g w) :=
  have h_of : ∀ c : A, wordToList (.of c) = [c] := Combinatorics.wordToList_of
  have h_mul : ∀ u v : FreeSemigroup A, wordToList (u * v) = wordToList u ++ wordToList v :=
    Combinatorics.wordToList_mul
  FreeSemigroup.recOnMul w
    (fun _ hc ↦ by
      obtain rfl := List.mem_singleton.mp (by rwa [h_of] at hc); exact ha)
    (fun _ _ _ ih hc ↦ by
      rw [map_mul, h_mul, List.mem_append]
      rcases List.mem_append.mp (by rwa [h_mul] at hc) with hbc | hbu
      · obtain rfl := List.mem_singleton.mp (by rwa [h_of] at hbc)
        exact .inl ha
      · exact .inr (ih hbu)) hb

private lemma length_add_one_le_length_apply_of_mem {A : Type*} (k : Substitution A) {a : A}
    (hk2 : 2 ≤ (k (.of a)).length) {w : FreeSemigroup A} (ha : a ∈ wordToList w) :
    w.length + 1 ≤ (k w).length :=
  have h_of : ∀ c : A, wordToList (.of c) = [c] := Combinatorics.wordToList_of
  have h_mul : ∀ u v : FreeSemigroup A, wordToList (u * v) = wordToList u ++ wordToList v :=
    Combinatorics.wordToList_mul
  FreeSemigroup.recOnMul w
    (fun _ hc ↦ by
      obtain rfl := List.mem_singleton.mp (by rwa [h_of] at hc)
      simpa using hk2)
    (fun c u _ ih hc ↦ by
      rw [map_mul, FreeSemigroup.length_mul, FreeSemigroup.length_mul, FreeSemigroup.length_of]
      rcases List.mem_append.mp (by rwa [h_mul] at hc) with hac | hau
      · obtain rfl := List.mem_singleton.mp (by rwa [h_of] at hac)
        have := k.length_le_length_apply u; omega
      · have := k.one_le_length_apply (.of c); have := ih hau; omega) ha

private lemma length_apply_eq_of_forall_one {A : Type*} {f : Substitution A}
    (hf : ∀ a : A, (f (.of a)).length = 1) (w : FreeSemigroup A) : (f w).length = w.length :=
  FreeSemigroup.recOnMul w hf fun a _ _ ih ↦ by
    rw [map_mul, FreeSemigroup.length_mul, FreeSemigroup.length_mul, FreeSemigroup.length_of,
      hf a, ih]

section FiniteAlphabetHull

variable {A : Type*} [Finite A] [TopologicalSpace A]

/-- Over a finite topological alphabet `A`, the hull `semigroupHull S` of an irreducible
substitution semigroup `S` is nonempty if and only if some `f ∈ S` expands at least one letter
`a : A` to a word of length at least `2`. -/
theorem nonempty_semigroupHull_iff_exists_two_le_length {S : Subsemigroup (Substitution A)}
    (hirr : IsIrreducibleSemigroup S) :
    (semigroupHull S).Nonempty ↔ ∃ f ∈ S, ∃ a : A, 2 ≤ (f (.of a)).length := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨f, hf, a, hfa⟩ ↦ ?_⟩
  · rcases mem_semigroupHull.mp hx with ⟨a, hxa⟩
    have hne : (infForwardLimitSetOf S {a}).Nonempty :=
      nonempty_iff_ne_empty.mpr fun h ↦ by simp [semigroupHullOf_def, h] at hxa
    rcases hne with ⟨y, hy⟩
    rcases mem_infForwardLimitSetOf_singleton_iff_exists_tendsto.mp hy with ⟨seq, hseq, hlim⟩
    obtain ⟨n, hn⟩ :=
      ((WordExt.tendsto_length_atTop_of_tendsto_infinite hlim).eventually_ge_atTop 2).exists
    exact ⟨seq n, hseq n, a, hn⟩
  · obtain ⟨b, hb⟩ :=
      List.exists_mem_of_ne_nil _ (Combinatorics.wordToList_ne_nil (f (.of a)))
    obtain ⟨g, hg, ha_gb⟩ := hirr b a
    let k : Substitution A := g * f
    have ha_k : a ∈ wordToList (k (.of a)) := mem_wordToList_apply_of_mem g hb ha_gb
    have hk2 : 2 ≤ (k (.of a)).length := hfa.trans (g.length_le_length_apply _)
    have hpow : ∀ n : ℕ, k ^ (n + 1) ∈ S ∧ a ∈ wordToList ((k ^ (n + 1)) (.of a)) ∧
        n + 2 ≤ ((k ^ (n + 1)) (.of a)).length := fun n ↦ by
      induction n with
      | zero => simpa using ⟨mul_mem hg hf, ha_k, hk2⟩
      | succ n ih =>
        rw [pow_succ']
        refine ⟨mul_mem (mul_mem hg hf) ih.1, ?_⟩
        rw [Combinatorics.Substitution.mul_apply]
        refine ⟨mem_wordToList_apply_of_mem k ih.2.1 ha_k, ?_⟩
        have := length_add_one_le_length_apply_of_mem k hk2 ih.2.1; have := ih.2.2; omega
    have hlen : Tendsto (fun n ↦ ((k ^ (n + 1)) (.of a)).length) atTop atTop :=
      tendsto_atTop.mpr fun M ↦
        eventually_atTop.mpr ⟨M, fun n hn ↦ by have := (hpow n).2.2; omega⟩
    obtain ⟨y, _, _, hy, _⟩ :=
      exists_subseq_tendsto_infinite_mem (mem_singleton a) (fun n ↦ (hpow n).1) hlen
    exact ⟨y, mem_semigroupHull.mpr
      ⟨a, infForwardLimitSetOf_singleton_subset_semigroupHullOf S a hy⟩⟩

/-- Over a finite topological alphabet `A`, the hull of an irreducible substitution semigroup
`Subsemigroup.closure F` is nonempty if and only if some generator `f ∈ F` expands at least one
letter `a : A` to a word of length at least `2`. -/
theorem nonempty_semigroupHull_closure_iff_exists_two_le_length {F : Set (Substitution A)}
    (hirr : IsIrreducibleSemigroup (Subsemigroup.closure F)) :
    (semigroupHull (Subsemigroup.closure F)).Nonempty ↔
      ∃ f ∈ F, ∃ a : A, 2 ≤ (f (.of a)).length := by
  refine ⟨fun hne ↦ ?_, fun ⟨f, hf, a, ha⟩ ↦ (nonempty_semigroupHull_iff_exists_two_le_length
    hirr).mpr ⟨f, Subsemigroup.subset_closure hf, a, ha⟩⟩
  rcases (nonempty_semigroupHull_iff_exists_two_le_length hirr).mp hne with ⟨g, hg, a, ha⟩
  by_contra! hlt
  have h1 : ∀ k ∈ Subsemigroup.closure F, ∀ b : A, (k (.of b)).length = 1 := fun k hk ↦
    Subsemigroup.closure_induction
      (fun f hf b ↦ by have := f.one_le_length_apply (.of b); have := hlt f hf b; omega)
      (fun f₁ f₂ _ _ ih₁ ih₂ b ↦ by
        rw [Combinatorics.Substitution.mul_apply, length_apply_eq_of_forall_one ih₁, ih₂ b]) hk
  have := h1 g hg a; omega

variable [DiscreteTopology A]

private lemma semigroupHullOf_subset_semigroupHullOf {S : Subsemigroup (Substitution A)}
    (hirr : IsIrreducibleSemigroup S) (a b : A) : semigroupHullOf S a ⊆ semigroupHullOf S b := by
  rcases (semigroupHullOf S b).eq_empty_or_nonempty with hb_empty | hb_ne
  · have ha : infForwardLimitSetOf S {a} = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
      rcases mem_infForwardLimitSetOf_singleton_iff_exists_tendsto.mp hu with ⟨seq, hseq, hlim⟩
      obtain ⟨g, hg, ha_in_gb⟩ := hirr b a
      have hmul_len : Tendsto (fun n ↦ ((seq n * g) (.of b)).length) atTop atTop :=
        tendsto_atTop_mono (fun n ↦ by
          rw [Combinatorics.Substitution.mul_apply, (seq n).length_apply_eq_sum (g (.of b))]
          exact List.le_sum_of_mem (List.mem_map_of_mem ha_in_gb))
          (WordExt.tendsto_length_atTop_of_tendsto_infinite hlim)
      obtain ⟨y, _, _, hy_mem, _⟩ := exists_subseq_tendsto_infinite_mem (S := S) (mem_singleton b)
        (fun n ↦ mul_mem (hseq n) hg) hmul_len
      exact hb_empty.subset (infForwardLimitSetOf_singleton_subset_semigroupHullOf S b hy_mem)
    simp [semigroupHullOf_def, ha]
  · exact semigroupHullOf_subset hirr hb_ne (isClosed_semigroupHullOf S b)
      (isSemigroupInvariant_semigroupHullOf S b) (isShiftInvariant_semigroupHullOf S b) a

/-- Over a finite discrete alphabet `A`, an irreducible substitution semigroup `S` has equal letter
hulls `semigroupHullOf S a = semigroupHullOf S b` for all `a, b : A`. -/
theorem semigroupHullOf_eq {S : Subsemigroup (Substitution A)} (hirr : IsIrreducibleSemigroup S)
    (a b : A) : semigroupHullOf S a = semigroupHullOf S b :=
  Subset.antisymm (semigroupHullOf_subset_semigroupHullOf hirr a b)
    (semigroupHullOf_subset_semigroupHullOf hirr b a)

/-- Over a finite discrete alphabet `A`, the hull `semigroupHull S` of an irreducible substitution
semigroup `S` coincides with `semigroupHullOf S a` for every letter `a : A`. -/
theorem semigroupHull_eq_semigroupHullOf {S : Subsemigroup (Substitution A)}
    (hirr : IsIrreducibleSemigroup S) (a : A) : semigroupHull S = semigroupHullOf S a := by
  have _ : Nonempty A := ⟨a⟩
  rw [semigroupHull_def]
  simp_rw [fun b ↦ semigroupHullOf_eq hirr b a, iUnion_const]

/-- Over a finite discrete alphabet `A`, the hull of an irreducible substitution semigroup `S` is
closed, `S`-invariant, shift-invariant, and contained in every nonempty closed `S`-invariant and
shift-invariant subset of `ℕ → A`. -/
theorem semigroupHull_isClosed_invariant_and_subset {S : Subsemigroup (Substitution A)}
    (hirr : IsIrreducibleSemigroup S) :
    IsClosed (semigroupHull S) ∧ IsSemigroupInvariant S (semigroupHull S) ∧
      IsShiftInvariant (semigroupHull S) ∧
      ∀ X : Set (ℕ → A), X.Nonempty → IsClosed X → IsSemigroupInvariant S X →
        IsShiftInvariant X → semigroupHull S ⊆ X :=
  ⟨isClosed_semigroupHull S, isSemigroupInvariant_semigroupHull S,
    isShiftInvariant_semigroupHull S, fun X hXne hXcl hXinv hXsh ↦ by
      rw [semigroupHull_def]
      exact iUnion_subset fun a ↦ semigroupHullOf_subset hirr hXne hXcl hXinv hXsh a⟩

/-- Over a finite discrete alphabet `A`, if `S` is an irreducible substitution semigroup containing
some `f ∈ S` and `a : A` with `2 ≤ (f (.of a)).length`, then `semigroupHull S` is the least element
of the poset of nonempty closed `S`-invariant and shift-invariant subsets of `ℕ → A`. -/
theorem isLeast_semigroupHull {S : Subsemigroup (Substitution A)}
    (hirr : IsIrreducibleSemigroup S) (hexp : ∃ f ∈ S, ∃ a : A, 2 ≤ (f (.of a)).length) :
    IsLeast {X : Set (ℕ → A) |
      X.Nonempty ∧ IsClosed X ∧ IsSemigroupInvariant S X ∧ IsShiftInvariant X}
      (semigroupHull S) := by
  rcases semigroupHull_isClosed_invariant_and_subset hirr with ⟨hcl, hinv, hsh, hmin⟩
  exact ⟨⟨(nonempty_semigroupHull_iff_exists_two_le_length hirr).mpr hexp, hcl, hinv, hsh⟩,
    fun X ⟨hXne, hXcl, hXinv, hXsh⟩ ↦ hmin X hXne hXcl hXinv hXsh⟩

/-- Over a finite discrete alphabet `A`, if `S = Subsemigroup.closure F` is irreducible and some
generator `f ∈ F` expands some letter `a : A` to length at least `2`, then `semigroupHull S` is the
least nonempty closed `S`-invariant and shift-invariant subset of `ℕ → A`. -/
theorem isLeast_semigroupHull_closure {F : Set (Substitution A)}
    (hirr : IsIrreducibleSemigroup (Subsemigroup.closure F))
    (hexp : ∃ f ∈ F, ∃ a : A, 2 ≤ (f (.of a)).length) :
    IsLeast {X : Set (ℕ → A) |
      X.Nonempty ∧ IsClosed X ∧
        IsSemigroupInvariant (Subsemigroup.closure F) X ∧ IsShiftInvariant X}
      (semigroupHull (Subsemigroup.closure F)) := by
  rcases hexp with ⟨f, hf, a, ha⟩
  exact isLeast_semigroupHull hirr ⟨f, Subsemigroup.subset_closure hf, a, ha⟩

end FiniteAlphabetHull

/-! ### 4. Permutative Binary Counterexample, Theorem 10.5 Refutation, and Non-Vacuity Witness -/

/-- Binary letter-swapping substitution `false ↦ true, true ↦ false` on `Bool`. -/
@[expose] def letterSwapSubst : Substitution Bool :=
  Substitution.ofLetterMap fun b ↦ .of (!b)

theorem letterSwapSubst_def : letterSwapSubst = Substitution.ofLetterMap fun b ↦ .of (!b) := rfl

@[simp, grind =] theorem letterSwapSubst_of (b : Bool) : letterSwapSubst (.of b) = .of (!b) := by
  rw [letterSwapSubst_def, Combinatorics.Substitution.ofLetterMap_apply_of]

/-- The monogenic substitution semigroup `Subsemigroup.closure {letterSwapSubst}` on `Bool` is
irreducible. -/
theorem isIrreducibleSemigroup_closure_letterSwapSubst :
    IsIrreducibleSemigroup
      (Subsemigroup.closure ({letterSwapSubst} : Set (Substitution Bool))) := by
  have hm : letterSwapSubst ∈ Subsemigroup.closure ({letterSwapSubst} : Set _) :=
    Subsemigroup.subset_closure (mem_singleton _)
  intro a b; cases a <;> cases b
  · exact ⟨letterSwapSubst * letterSwapSubst, mul_mem hm hm, by simp⟩
  · exact ⟨letterSwapSubst, hm, by simp⟩
  · exact ⟨letterSwapSubst, hm, by simp⟩
  · exact ⟨letterSwapSubst * letterSwapSubst, mul_mem hm hm, by simp⟩

/-- The hull of the irreducible permutative semigroup `Subsemigroup.closure {letterSwapSubst}` on
`Bool` is empty. -/
theorem semigroupHull_closure_letterSwapSubst_eq_empty :
    semigroupHull (Subsemigroup.closure ({letterSwapSubst} : Set (Substitution Bool))) = ∅ := by
  rw [← not_nonempty_iff_eq_empty, nonempty_semigroupHull_closure_iff_exists_two_le_length
    isIrreducibleSemigroup_closure_letterSwapSubst]
  rintro ⟨_, hf, a, ha⟩
  rw [mem_singleton_iff.mp hf, letterSwapSubst_of, FreeSemigroup.length_of] at ha; omega

/-- The hull `semigroupHull (Subsemigroup.closure {letterSwapSubst})` is not the least nonempty
closed semigroup-invariant and shift-invariant subset of `ℕ → Bool`. -/
theorem not_isLeast_semigroupHull_closure_letterSwapSubst :
    ¬ IsLeast {X : Set (ℕ → Bool) |
      X.Nonempty ∧ IsClosed X ∧
        IsSemigroupInvariant (Subsemigroup.closure {letterSwapSubst}) X ∧ IsShiftInvariant X}
      (semigroupHull (Subsemigroup.closure {letterSwapSubst})) := fun ⟨⟨hne, _⟩, _⟩ ↦ by
  rw [semigroupHull_closure_letterSwapSubst_eq_empty] at hne; exact not_nonempty_empty hne

private lemma actInf_letterSwapSubst_apply (x : ℕ → Bool) (n : ℕ) :
    letterSwapSubst.actInf x n = !(x n) := by
  induction n generalizing x with
  | zero =>
    have h_fl : ∀ (f : Substitution Bool) (b : Bool), f.firstLetter b = (f (.of b)).head :=
      Combinatorics.Substitution.firstLetter_def
    rw [Substitution.actInf_zero, h_fl, letterSwapSubst_of]
    rfl
  | succ n ih =>
    have h_of : ∀ b : Bool, wordToList (.of b) = [b] := Combinatorics.wordToList_of
    have hx : PiNat.prependWord [x 0] (fun j ↦ x (1 + j)) = x :=
      PiNat.prependWord_eq_self (w := [x 0]) (y := x) fun i hi ↦ by
        obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; rfl
    conv_lhs => rw [← hx]
    rw [letterSwapSubst.actInf_prependWord_of, letterSwapSubst_of, h_of]
    have hstep := PiNat.prependWord_apply_length_add [!(x 0)]
      (letterSwapSubst.actInf fun j ↦ x (1 + j)) n
    rw [List.length_singleton, Nat.add_comm 1 n, ih, Nat.add_comm 1 n] at hstep; exact hstep

private lemma pair_mem_letterSwap_poset {z : ℕ → Bool}
    (hz : SymbolicDynamics.FullShift.shift 1 z ∈ ({z, fun n ↦ !(z n)} : Set (ℕ → Bool))) :
    ({z, fun n ↦ !(z n)} : Set (ℕ → Bool)) ∈ {X : Set (ℕ → Bool) |
      X.Nonempty ∧ IsClosed X ∧
        IsSemigroupInvariant (Subsemigroup.closure {letterSwapSubst}) X ∧ IsShiftInvariant X} := by
  have hnot : ∀ x ∈ ({z, fun n ↦ !(z n)} : Set (ℕ → Bool)),
      (fun n ↦ !(x n)) ∈ ({z, fun n ↦ !(z n)} : Set (ℕ → Bool)) := by
    rintro _ (rfl | rfl); exacts [.inr rfl, .inl (by simp)]
  refine ⟨⟨z, .inl rfl⟩, ((finite_singleton _).insert z).isClosed, fun g hg ↦ ?_, ?_⟩
  · exact Subsemigroup.closure_induction
      (fun f hf x hx ↦ by
        rw [mem_singleton_iff.mp hf]; convert hnot x hx using 1
        ext n; exact actInf_letterSwapSubst_apply x n)
      (fun _ _ _ _ ih₁ ih₂ x hx ↦ by rw [Substitution.actInf_mul]; exact ih₁ _ (ih₂ x hx)) hg
  · rintro _ ⟨_, rfl | rfl, rfl⟩; exacts [hz, hnot _ hz]

/-- The poset of nonempty closed `(Subsemigroup.closure {letterSwapSubst})`-invariant and
shift-invariant subsets of `ℕ → Bool` has no least element. -/
theorem not_exists_isLeast_closure_letterSwapSubst :
    ¬ ∃ L : Set (ℕ → Bool), IsLeast {X : Set (ℕ → Bool) | X.Nonempty ∧ IsClosed X ∧
      IsSemigroupInvariant (Subsemigroup.closure {letterSwapSubst}) X ∧ IsShiftInvariant X} L := by
  rintro ⟨L, ⟨⟨x, hx⟩, -⟩, hL⟩
  have hc := hL (pair_mem_letterSwap_poset (z := fun _ ↦ false) (.inl rfl)) hx
  have hp := hL (pair_mem_letterSwap_poset (z := fun n ↦ decide (n % 2 = 0)) (.inr (by
    ext n; rw [SymbolicDynamics.FullShift.shift_apply, ← decide_not, decide_eq_decide]; omega))) hx
  have hx_eq : x 0 = x 1 := by rcases hc with rfl | rfl <;> rfl
  have hx_ne : x 0 ≠ x 1 := by rcases hp with rfl | rfl <;> decide
  exact hx_ne hx_eq

/-- Universally quantified refutation of the unguarded statement of Theorem 10.5 (`\label{thmK}`):
for a finite nonempty generating set `F` over a finite discrete nontrivial alphabet `A` whose
generated semigroup is irreducible, `semigroupHull (Subsemigroup.closure F)` need not be the
least nonempty closed invariant subset of `ℕ → A`. -/
theorem not_forall_isLeast_semigroupHull :
    ¬ ∀ (A : Type) [Finite A] [Nontrivial A] [TopologicalSpace A] [DiscreteTopology A]
      (F : Set (Substitution A)),
      F.Finite → F.Nonempty → IsIrreducibleSemigroup (Subsemigroup.closure F) →
      IsLeast {X : Set (ℕ → A) |
        X.Nonempty ∧ IsClosed X ∧
          IsSemigroupInvariant (Subsemigroup.closure F) X ∧ IsShiftInvariant X}
        (semigroupHull (Subsemigroup.closure F)) := fun h ↦
  not_isLeast_semigroupHull_closure_letterSwapSubst
    (h Bool {letterSwapSubst} (finite_singleton _) (singleton_nonempty _)
      isIrreducibleSemigroup_closure_letterSwapSubst)

private def fibBoolSubst : Substitution Bool :=
  Substitution.ofLetterMap fun b ↦ match b with
    | false => .of false * .of true
    | true => .of false

private lemma fibBoolSubst_false : fibBoolSubst (.of false) = .of false * .of true := by
  rw [fibBoolSubst, Combinatorics.Substitution.ofLetterMap_apply_of]

private lemma fibBoolSubst_true : fibBoolSubst (.of true) = .of false := by
  rw [fibBoolSubst, Combinatorics.Substitution.ofLetterMap_apply_of]

/-- Non-vacuity witness showing that the standing hypotheses of `isLeast_semigroupHull_closure`
(including the expansion condition `∃ f ∈ F, ∃ a : A, 2 ≤ (f (.of a)).length`) are jointly
satisfiable on a nontrivial finite discrete alphabet `Bool`. -/
theorem exists_nonvacuous_isLeast_semigroupHull_closure :
    ∃ (A : Type) (_ : Finite A) (_ : Nontrivial A) (_ : TopologicalSpace A)
      (_ : DiscreteTopology A) (F : Set (Substitution A)),
      F.Finite ∧ F.Nonempty ∧ IsIrreducibleSemigroup (Subsemigroup.closure F) ∧
      (∃ f ∈ F, ∃ a : A, 2 ≤ (f (.of a)).length) ∧
      IsLeast {X : Set (ℕ → A) |
        X.Nonempty ∧ IsClosed X ∧
          IsSemigroupInvariant (Subsemigroup.closure F) X ∧ IsShiftInvariant X}
        (semigroupHull (Subsemigroup.closure F)) := by
  let F : Set (Substitution Bool) := {fibBoolSubst}
  have hm : fibBoolSubst ∈ Subsemigroup.closure F := Subsemigroup.subset_closure (mem_singleton _)
  have hirr : IsIrreducibleSemigroup (Subsemigroup.closure F) := by
    intro a b; cases a <;> cases b
    · exact ⟨fibBoolSubst, hm, by simp [fibBoolSubst_false]⟩
    · exact ⟨fibBoolSubst, hm, by simp [fibBoolSubst_false]⟩
    · exact ⟨fibBoolSubst, hm, by simp [fibBoolSubst_true]⟩
    · exact ⟨fibBoolSubst * fibBoolSubst, mul_mem hm hm, by
        simp [Combinatorics.Substitution.mul_apply, fibBoolSubst_true, fibBoolSubst_false]⟩
  have hexp : ∃ f ∈ F, ∃ a : Bool, 2 ≤ (f (.of a)).length :=
    ⟨fibBoolSubst, mem_singleton _, false, by simp [fibBoolSubst_false]⟩
  exact ⟨Bool, inferInstance, inferInstance, inferInstance, inferInstance, F,
    finite_singleton _, singleton_nonempty _, hirr, hexp, isLeast_semigroupHull_closure hirr hexp⟩

end IrreducibleHull

end Papers.arxiv_2305_00078
