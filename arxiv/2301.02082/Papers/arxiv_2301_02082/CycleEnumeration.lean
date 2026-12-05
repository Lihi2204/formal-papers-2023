module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasmin Aguillon, Eric Burkholder, Xingyu
   Cheng, Spencer Eddins, Emma Harrell, Kenji Kozai, Elijah Leake, Pedro Morales, "Linking
   number of monotonic cycles in random book embeddings of complete graphs", arXiv:2301.02082,
   https://arxiv.org/abs/2301.02082v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02082.InteriorEdges
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Enumeration of Disjoint Monotonic Cycles by Interior Edge Count

This module formalizes the correspondence between vertex subsets and monotonic cycles in $K_N$,
Theorem 7 (, `rev4.tex` lines 624–677) counting
pairs of disjoint undirected monotonic cycles in $K_{m+n}$ with $i$ interior edges each, the
Vandermonde summation identity $\sum_{i=1}^n \binom{n}{n-i}\binom{n-1}{n-i} = \binom{2n-1}{n-1}$,
and Table 3 for $n = 3, 4$.

## Main declarations

- `strictlyIncreasingCycleOfFinset`: canonical strictly increasing oriented $k$-cycle on a
  $k$-element vertex subset `S : Finset (Fin N)`.
- `exists_cyclicShift_of_isStrictlyIncreasing_of_image_eq`,
  `exists_cyclicShift_of_isMonotonic_of_image_eq`: uniqueness of strictly increasing and
  monotonic cycles on a fixed vertex subset `S` up to cyclic shift and orientation reversal.
- `monotonicCycleSetoid`, `monotonicCycleSetoid_iff_cyclicShift_or_reverse`,
  `UndirectedMonotonicCycle`, `undirectedMonotonicCycleEquivFinset`,
  `UndirectedMonotonicCycle.interiorEdgeCount`: quotient carrier of undirected monotonic $k$-cycles
  in $K_N$ modulo cyclic shift and orientation reversal, equivalence with $k$-element subsets of
  `Fin N`, and well-defined interior edge count.
- `DisjointMonotonicCyclePairNE`, `DisjointMonotonicCyclePairEq`,
  `UnorderedDisjointMonotonicCyclePair`: finite types representing ordered pairs `(S, T)` of
  disjoint vertex subsets of sizes `m, n` and unordered `Sym2` pairs of disjoint vertex subsets in
  $K_{2n}$ and $K_{m+n}$ with `i` boundary transitions each.
- `card_disjointMonotonicCyclePairNE`, `card_disjointMonotonicCyclePairEq`,
  `card_unorderedDisjointMonotonicCyclePair_ne`, `card_unorderedDisjointMonotonicCyclePair_eq`:
  **Theorem 7** — exact enumeration $\binom{m}{m-i}\binom{n-1}{n-i} +
  \binom{n}{n-i}\binom{m-1}{m-i}$
  for $m \ne n$ and $\binom{n}{n-i}\binom{n-1}{n-i}$ for $m = n$.
- `sum_card_disjointMonotonicCyclePairEq`: Vandermonde summation over $1 \le i \le n$ yielding
  $\binom{2n-1}{n-1}$.

## Source correspondence

- Section 4, Theorem 7 (, `rev4.tex` lines 624–663).
- Section 4, Vandermonde identity and Table 3
  (, `rev4.tex` lines 665–703).

## Formalization Notes

None in this module (Theorem 7 generalizes cleanly from $2 \le i \le \min(m, n)$ to
$1 \le i \le \min(m, n)$, matching Table 3 column $i = 1$).
-/

@[expose] public section

namespace Papers.arxiv_2301_02082

/-! ### Correspondence between `k`-subsets and monotonic oriented `k`-cycles -/

section CycleSubsetBridge

/-- Canonical strictly increasing oriented `k`-cycle supported on `S : Finset (Fin N)`. -/
def strictlyIncreasingCycleOfFinset {N k : ℕ} (hk : 3 ≤ k)
    (S : Finset (Fin N)) (hS : S.card = k) : OrientedCycle N k where
  verts := S.orderEmbOfFin hS
  three_le := hk
  injective := (S.orderEmbOfFin hS).injective

/-- The vertex image of `strictlyIncreasingCycleOfFinset hk S hS` is `S`. -/
@[simp]
theorem strictlyIncreasingCycleOfFinset_image {N k : ℕ} (hk : 3 ≤ k)
    (S : Finset (Fin N)) (hS : S.card = k) :
    Finset.univ.image (strictlyIncreasingCycleOfFinset hk S hS).verts = S := by
  ext x; simp only [strictlyIncreasingCycleOfFinset, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨r, hr⟩ ↦ hr ▸ S.orderEmbOfFin_mem hS r, fun hx ↦ ?_⟩
  rcases (S.range_orderEmbOfFin hS ▸ hx : x ∈ Set.range (S.orderEmbOfFin hS)) with ⟨r, rfl⟩
  exact ⟨r, rfl⟩

/-- `strictlyIncreasingCycleOfFinset hk S hS` is strictly increasing. -/
theorem strictlyIncreasingCycleOfFinset_isStrictlyIncreasing {N k : ℕ} (hk : 3 ≤ k)
    (S : Finset (Fin N)) (hS : S.card = k) :
    (strictlyIncreasingCycleOfFinset hk S hS).IsStrictlyIncreasing := by
  refine ⟨⟨0, by omega⟩, fun r ↦ ?_⟩; have hr := r.isLt
  have h0 : cycShift k ⟨0, by omega⟩ r.val = ⟨r.val, by omega⟩ :=
    Fin.ext (by rw [cycShift_def]; dsimp only; rw [zero_add]; exact Nat.mod_eq_of_lt (by omega))
  have h1 : cycShift k ⟨0, by omega⟩ (r.val + 1) = ⟨r.val + 1, by omega⟩ :=
    Fin.ext (by rw [cycShift_def]; dsimp only; rw [zero_add]; exact Nat.mod_eq_of_lt (by omega))
  dsimp only [strictlyIncreasingCycleOfFinset]; rw [h0, h1]
  exact (S.orderEmbOfFin hS).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r.val))

/-- The interior edge count of `strictlyIncreasingCycleOfFinset hk S hS` equals
`boundaryTransitionCount N S`. -/
theorem strictlyIncreasingCycleOfFinset_interiorEdgeCount {N k : ℕ} (hk : 3 ≤ k)
    (S : Finset (Fin N)) (hS : S.card = k) :
    (strictlyIncreasingCycleOfFinset hk S hS).interiorEdgeCount =
      boundaryTransitionCount N S := by
  rw [interiorEdgeCount_eq_boundaryTransitionCount_of_isStrictlyIncreasing
        (strictlyIncreasingCycleOfFinset_isStrictlyIncreasing hk S hS),
      strictlyIncreasingCycleOfFinset_image]

/-- Any strictly increasing `k`-cycle with vertex set `S` is a cyclic shift of
`strictlyIncreasingCycleOfFinset`. -/
theorem exists_cyclicShift_of_isStrictlyIncreasing_of_image_eq {N k : ℕ}
    {C : OrientedCycle N k} {S : Finset (Fin N)} (hS : S.card = k)
    (hinc : C.IsStrictlyIncreasing) (himg : Finset.univ.image C.verts = S) :
    ∃ s : Fin k, ∀ r : Fin k,
      C.verts (cycShift k s r.val) =
        (strictlyIncreasingCycleOfFinset C.three_le S hS).verts r := by
  rcases hinc with ⟨s, hs⟩; have hk := C.three_le
  let f : Fin k → Fin N := fun r ↦ C.verts (cycShift k s r.val)
  have hf_mem : ∀ r : Fin k, f r ∈ S := fun r ↦ himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hf_strict : StrictMono f := by
    intro a b hab; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
    induction d generalizing b with
    | zero =>
      rw [show b = ⟨a.val + 1, by omega⟩ from Fin.ext (by omega)]
      exact hs ⟨a.val, by omega⟩
    | succ d ih =>
      have hb_lt : b.val < k := b.isLt
      exact lt_trans
        (ih (show a < (⟨a.val + 1 + d, by omega⟩ : Fin k) from Fin.mk_lt_mk.mpr (by omega))
          (by dsimp only; omega))
        (congrArg (fun n ↦ C.verts (cycShift k s n)) (show a.val + 1 + d + 1 = b.val by omega) ▸
          hs ⟨a.val + 1 + d, by omega⟩)
  exact ⟨s, fun r ↦ congrFun (Finset.orderEmbOfFin_unique hS hf_mem hf_strict) r⟩

private lemma cycShift_cycShift {k : ℕ} (hk : 0 < k) (s₁ s₂ r : Fin k) :
    cycShift k s₁ (cycShift k s₂ r.val).val =
      cycShift k ⟨(s₁.val + s₂.val) % k, Nat.mod_lt _ hk⟩ r.val := by
  apply Fin.ext
  rw [cycShift_def, cycShift_def, cycShift_def]
  dsimp only
  rw [Nat.add_mod s₁.val ((s₂.val + r.val) % k) k, Nat.mod_mod, ← Nat.add_mod,
    Nat.add_mod ((s₁.val + s₂.val) % k) r.val k, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private lemma cycShift_invShift {k : ℕ} (hk : 0 < k) (s r : Fin k) :
    cycShift k s (cycShift k ⟨(k - s.val) % k, Nat.mod_lt _ hk⟩ r.val).val = r := by
  rw [cycShift_cycShift hk]
  apply Fin.ext
  rw [cycShift_def]
  dsimp only
  have hs := s.isLt
  have hr := r.isLt
  rw [Nat.add_mod s.val ((k - s.val) % k) k, Nat.mod_mod, ← Nat.add_mod,
    show s.val + (k - s.val) = k by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt hr]

private lemma rev_cycShift_rev {k : ℕ} (hk : 0 < k) (s r : Fin k) :
    (cycShift k s r.rev.val).rev =
      cycShift k ⟨(k - s.val) % k, Nat.mod_lt _ hk⟩ r.val := by
  apply Fin.ext
  rw [Fin.val_rev, cycShift_def, cycShift_def]
  dsimp only [Fin.rev]
  have hs_lt := s.isLt
  have hr_lt := r.isLt
  by_cases hs0 : s.val = 0
  · rw [hs0, Nat.sub_zero, Nat.mod_self, zero_add, zero_add,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hr_lt]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : k - s.val < k)]
    by_cases hle : s.val ≤ r.val
    · rw [show s.val + (k - (r.val + 1)) = k - 1 - (r.val - s.val) by omega,
        Nat.mod_eq_of_lt (by omega), show k - s.val + r.val = (r.val - s.val) + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [show s.val + (k - (r.val + 1)) = (s.val - 1 - r.val) + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega

private lemma rev_cycShift_invShift {k : ℕ} (hk : 0 < k) (s u : Fin k) :
    (cycShift k ⟨(k - s.val) % k, Nat.mod_lt _ hk⟩ u.val).rev =
      cycShift k s u.rev.val := by
  have h := rev_cycShift_rev hk ⟨(k - s.val) % k, Nat.mod_lt _ hk⟩ u.rev
  have hs := s.isLt
  have hinv : (⟨(k - ((k - s.val) % k)) % k, Nat.mod_lt _ hk⟩ : Fin k) = s := by
    apply Fin.ext; dsimp only
    by_cases hs0 : s.val = 0
    · simp [hs0]
    · rw [Nat.mod_eq_of_lt (by omega : k - s.val < k),
        show k - (k - s.val) = s.val by omega, Nat.mod_eq_of_lt hs]
  rwa [hinv, Fin.rev_rev] at h

/-- Any monotonic `k`-cycle with vertex set `S` is a cyclic shift of either
`strictlyIncreasingCycleOfFinset` or its orientation reversal. -/
theorem exists_cyclicShift_of_isMonotonic_of_image_eq {N k : ℕ}
    {C : OrientedCycle N k} {S : Finset (Fin N)} (hS : S.card = k)
    (hmon : C.IsMonotonic) (himg : Finset.univ.image C.verts = S) :
    (∃ s : Fin k, ∀ r : Fin k,
      C.verts (cycShift k s r.val) =
        (strictlyIncreasingCycleOfFinset C.three_le S hS).verts r) ∨
    (∃ s : Fin k, ∀ r : Fin k,
      C.verts (cycShift k s r.val) =
        (strictlyIncreasingCycleOfFinset C.three_le S hS).reverse.verts r) := by
  rcases hmon with hinc | hdec
  · exact Or.inl (exists_cyclicShift_of_isStrictlyIncreasing_of_image_eq hS hinc himg)
  · right; have hk := C.three_le
    have hrev_img : Finset.univ.image C.reverse.verts = S := by
      rw [← himg]; ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, OrientedCycle.reverse_verts]
      exact ⟨fun ⟨r, hr⟩ ↦ ⟨r.rev, hr⟩, fun ⟨r, hr⟩ ↦ ⟨r.rev, by simpa using hr⟩⟩
    rcases exists_cyclicShift_of_isStrictlyIncreasing_of_image_eq hS
      (OrientedCycle.isStrictlyIncreasing_reverse_iff.mpr hdec) hrev_img with ⟨s, hs⟩
    let s' : Fin k := ⟨(k - s.val) % k, Nat.mod_lt _ (by omega)⟩
    refine ⟨s', fun r ↦ ?_⟩; have hsr := hs r.rev; simp only [OrientedCycle.reverse_verts] at hsr
    rw [← rev_cycShift_rev (by omega) s r]; exact hsr

/-- Equivalence relation on monotonic oriented `k`-cycles in $K_N$ identifying cycles with the
same vertex subset. -/
def monotonicCycleSetoid (N k : ℕ) : Setoid { C : OrientedCycle N k // C.IsMonotonic } where
  r C₁ C₂ := Finset.univ.image C₁.1.verts = Finset.univ.image C₂.1.verts
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Characterization of equivalence in `monotonicCycleSetoid`. -/
@[simp]
theorem monotonicCycleSetoid_iff {N k : ℕ}
    (C₁ C₂ : { C : OrientedCycle N k // C.IsMonotonic }) :
    (monotonicCycleSetoid N k).r C₁ C₂ ↔
      Finset.univ.image C₁.1.verts = Finset.univ.image C₂.1.verts :=
  Iff.rfl

/-- Two monotonic oriented `k`-cycles in $K_N$ have the same vertex set if and only if `C₂.1`
is a cyclic shift of `C₁.1` or of `C₁.1.reverse`. -/
theorem monotonicCycleSetoid_iff_cyclicShift_or_reverse {N k : ℕ}
    (C₁ C₂ : { C : OrientedCycle N k // C.IsMonotonic }) :
    (monotonicCycleSetoid N k).r C₁ C₂ ↔
      (∃ s : Fin k, ∀ r : Fin k, C₂.1.verts r = C₁.1.verts (cycShift k s r.val)) ∨
      (∃ s : Fin k, ∀ r : Fin k,
        C₂.1.verts r = C₁.1.reverse.verts (cycShift k s r.val)) := by
  have hk : 0 < k := by have := C₁.1.three_le; omega
  let invS : Fin k → Fin k := fun s ↦ ⟨(k - s.val) % k, Nat.mod_lt _ hk⟩
  let addS : Fin k → Fin k → Fin k := fun s₁ s₂ ↦ ⟨(s₁.val + s₂.val) % k, Nat.mod_lt _ hk⟩
  constructor
  · intro himg
    rw [monotonicCycleSetoid_iff] at himg
    let S := Finset.univ.image C₁.1.verts
    have hS : S.card = k := by
      rw [Finset.card_image_of_injective _ C₁.1.injective, Finset.card_fin]
    have hpi : strictlyIncreasingCycleOfFinset C₁.1.three_le S hS =
        strictlyIncreasingCycleOfFinset C₂.1.three_le S hS := by
      cases Subsingleton.elim C₁.1.three_le C₂.1.three_le; rfl
    have h_same : ∀ (f : Fin k → Fin N),
        (∃ s₁, ∀ r, C₁.1.verts (cycShift k s₁ r.val) = f r) →
        (∃ s₂, ∀ r, C₂.1.verts (cycShift k s₂ r.val) = f r) →
        ∃ s, ∀ r, C₂.1.verts r = C₁.1.verts (cycShift k s r.val) := by
      rintro f ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
      refine ⟨addS s₁ (invS s₂), fun u ↦ ?_⟩
      have h2 := hs₂ (cycShift k (invS s₂) u.val)
      rw [cycShift_invShift hk] at h2; rw [← cycShift_cycShift hk, hs₁ _, h2]
    rcases exists_cyclicShift_of_isMonotonic_of_image_eq hS C₁.2 rfl with h1 | h1 <;>
      rcases exists_cyclicShift_of_isMonotonic_of_image_eq hS C₂.2 himg.symm with h2 | h2
    · exact Or.inl (h_same _ h1 (hpi ▸ h2))
    · rcases h1 with ⟨s₁, hs₁⟩; rcases h2 with ⟨s₂, hs₂⟩
      refine Or.inr ⟨invS (addS s₁ s₂), fun u ↦ ?_⟩
      rw [OrientedCycle.reverse_verts, rev_cycShift_invShift hk, ← cycShift_cycShift hk, hs₁ _]
      have h := hs₂ (cycShift k (invS s₂) u.val)
      rwa [cycShift_invShift hk, OrientedCycle.reverse_verts, rev_cycShift_invShift hk, ← hpi] at h
    · rcases h1 with ⟨s₁, hs₁⟩; rcases h2 with ⟨s₂, hs₂⟩
      refine Or.inr ⟨invS (addS s₁ s₂), fun u ↦ ?_⟩
      rw [OrientedCycle.reverse_verts, rev_cycShift_invShift hk, ← cycShift_cycShift hk, hs₁ _,
        OrientedCycle.reverse_verts, rev_cycShift_rev hk]
      have h := hs₂ (cycShift k (invS s₂) u.val)
      rwa [cycShift_invShift hk, ← hpi] at h
    · exact Or.inl (h_same _ h1 (hpi ▸ h2))
  · rintro (⟨s, hs⟩ | ⟨s, hs⟩) <;> rw [monotonicCycleSetoid_iff] <;> ext x <;>
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
    · exact ⟨fun ⟨r, hr⟩ ↦ ⟨cycShift k (invS s) r.val, by rw [hs, cycShift_invShift hk, hr]⟩,
        fun ⟨r, hr⟩ ↦ ⟨cycShift k s r.val, by rw [← hs, hr]⟩⟩
    · exact ⟨fun ⟨r, hr⟩ ↦ ⟨cycShift k (invS s) r.rev.val, by
          rw [hs, cycShift_invShift hk, OrientedCycle.reverse_verts, Fin.rev_rev, hr]⟩,
        fun ⟨r, hr⟩ ↦ ⟨(cycShift k s r.val).rev, by rw [← hr, hs, OrientedCycle.reverse_verts]⟩⟩

/-- Undirected monotonic `k`-cycles in $K_N$, defined as equivalence classes of monotonic
oriented `k`-cycles modulo cyclic shift and orientation reversal. -/
def UndirectedMonotonicCycle (N k : ℕ) : Type :=
  Quotient (monotonicCycleSetoid N k)

/-- Canonical equivalence between undirected monotonic `k`-cycles in $K_N$ (`3 ≤ k`) and
`k`-element subsets of `Fin N`. -/
def undirectedMonotonicCycleEquivFinset {N k : ℕ} (hk : 3 ≤ k) :
    UndirectedMonotonicCycle N k ≃ { S : Finset (Fin N) // S.card = k } where
  toFun := Quotient.lift
    (fun C : { C : OrientedCycle N k // C.IsMonotonic } ↦
      ⟨Finset.univ.image C.1.verts, by
        rw [Finset.card_image_of_injective _ C.1.injective, Finset.card_fin]⟩)
    (fun _ _ h ↦ Subtype.ext h)
  invFun S := Quotient.mk (monotonicCycleSetoid N k)
    ⟨strictlyIncreasingCycleOfFinset hk S.1 S.2,
      Or.inl (strictlyIncreasingCycleOfFinset_isStrictlyIncreasing hk S.1 S.2)⟩
  left_inv := Quotient.ind fun C ↦ Quotient.sound (strictlyIncreasingCycleOfFinset_image hk _ _)
  right_inv S := Subtype.ext (strictlyIncreasingCycleOfFinset_image hk S.1 S.2)

/-- Underlying vertex subset of a representative under `undirectedMonotonicCycleEquivFinset`. -/
@[simp]
theorem undirectedMonotonicCycleEquivFinset_mk {N k : ℕ} (hk : 3 ≤ k)
    (C : { C : OrientedCycle N k // C.IsMonotonic }) :
    (undirectedMonotonicCycleEquivFinset hk (Quotient.mk (monotonicCycleSetoid N k) C)).1 =
      Finset.univ.image C.1.verts :=
  rfl

/-- Inverse of `undirectedMonotonicCycleEquivFinset` via `strictlyIncreasingCycleOfFinset`. -/
@[simp]
theorem undirectedMonotonicCycleEquivFinset_symm_apply {N k : ℕ} (hk : 3 ≤ k)
    (S : { S : Finset (Fin N) // S.card = k }) :
    (undirectedMonotonicCycleEquivFinset hk).symm S =
      Quotient.mk (monotonicCycleSetoid N k)
        ⟨strictlyIncreasingCycleOfFinset hk S.1 S.2,
          Or.inl (strictlyIncreasingCycleOfFinset_isStrictlyIncreasing hk S.1 S.2)⟩ :=
  rfl

/-- Number of interior edges of an undirected monotonic `k`-cycle in $K_N$, well-defined on
equivalence classes via `interiorEdgeCount_eq_boundaryTransitionCount`. -/
noncomputable def UndirectedMonotonicCycle.interiorEdgeCount {N k : ℕ} :
    UndirectedMonotonicCycle N k → ℕ :=
  Quotient.lift (fun C : { C : OrientedCycle N k // C.IsMonotonic } ↦ C.1.interiorEdgeCount)
    fun C₁ C₂ (h : Finset.univ.image C₁.1.verts = Finset.univ.image C₂.1.verts) ↦ by
      rw [interiorEdgeCount_eq_boundaryTransitionCount C₁.2,
          interiorEdgeCount_eq_boundaryTransitionCount C₂.2, h]

/-- Evaluation of `UndirectedMonotonicCycle.interiorEdgeCount` on a quotient representative. -/
@[simp]
theorem UndirectedMonotonicCycle.interiorEdgeCount_mk {N k : ℕ}
    (C : { C : OrientedCycle N k // C.IsMonotonic }) :
    UndirectedMonotonicCycle.interiorEdgeCount (Quotient.mk (monotonicCycleSetoid N k) C) =
      C.1.interiorEdgeCount :=
  rfl

/-- The interior edge count of an undirected monotonic `k`-cycle equals
`boundaryTransitionCount N (undirectedMonotonicCycleEquivFinset hk c).1`. -/
theorem UndirectedMonotonicCycle.interiorEdgeCount_eq_boundaryTransitionCount {N k : ℕ}
    (hk : 3 ≤ k) (c : UndirectedMonotonicCycle N k) :
    c.interiorEdgeCount =
      boundaryTransitionCount N (undirectedMonotonicCycleEquivFinset hk c).1 := by
  induction c using Quotient.ind with
  | _ C =>
    exact Papers.arxiv_2301_02082.interiorEdgeCount_eq_boundaryTransitionCount C.2

end CycleSubsetBridge

/-! ### Finite types of pairs of disjoint undirected monotonic cycles -/

section CyclePairTypes

/-- Ordered pairs `(S, T)` of disjoint subsets of `Fin (m + n)` of cardinalities `m` and `n`
with `boundaryTransitionCount (m + n) S = i` and `boundaryTransitionCount (m + n) T = i`. -/
def DisjointMonotonicCyclePairNE (m n i : ℕ) : Type :=
  { p : Finset (Fin (m + n)) × Finset (Fin (m + n)) //
    p.1.card = m ∧ p.2.card = n ∧ Disjoint p.1 p.2 ∧
    boundaryTransitionCount (m + n) p.1 = i ∧ boundaryTransitionCount (m + n) p.2 = i }

/-- Unordered pairs `s(A, B)` of disjoint `n`-subsets of `Fin (2 * n)` each having
`boundaryTransitionCount (2 * n) _ = i`, representing unordered pairs of disjoint undirected
monotonic `n`-cycles in $K_{2n}$. -/
def DisjointMonotonicCyclePairEq (n i : ℕ) : Type :=
  { e : Sym2 (Finset (Fin (2 * n))) //
    ∀ a b, e = s(a, b) → a.card = n ∧ b.card = n ∧ Disjoint a b ∧
      boundaryTransitionCount (2 * n) a = i ∧ boundaryTransitionCount (2 * n) b = i }

/-- Unordered pairs `s(A, B)` of disjoint subsets of `Fin (m + n)` of sizes `m` and `n` each
having `boundaryTransitionCount (m + n) _ = i`, representing unordered pairs of disjoint
undirected monotonic `m`- and `n`-cycles in $K_{m+n}$ for general `m, n`. -/
def UnorderedDisjointMonotonicCyclePair (m n i : ℕ) : Type :=
  { e : Sym2 (Finset (Fin (m + n))) //
    ∃ A B, e = s(A, B) ∧ A.card = m ∧ B.card = n ∧ Disjoint A B ∧
      boundaryTransitionCount (m + n) A = i ∧ boundaryTransitionCount (m + n) B = i }

/-- `Fintype` instance on `DisjointMonotonicCyclePairNE m n i`. -/
@[instance_reducible]
noncomputable instance instFintypeDisjointMonotonicCyclePairNE (m n i : ℕ) :
    Fintype (DisjointMonotonicCyclePairNE m n i) := by
  classical
  exact Subtype.fintype _

/-- `Fintype` instance on `DisjointMonotonicCyclePairEq n i`. -/
@[instance_reducible]
noncomputable instance instFintypeDisjointMonotonicCyclePairEq (n i : ℕ) :
    Fintype (DisjointMonotonicCyclePairEq n i) := by
  classical
  exact Subtype.fintype _

/-- `Fintype` instance on `UnorderedDisjointMonotonicCyclePair m n i`. -/
@[instance_reducible]
noncomputable instance instFintypeUnorderedDisjointMonotonicCyclePair (m n i : ℕ) :
    Fintype (UnorderedDisjointMonotonicCyclePair m n i) := by
  classical
  exact Subtype.fintype _

end CyclePairTypes

/-! ### Enumeration of disjoint monotonic cycles (Theorem 7 and Table 3) -/

section Theorem7

private lemma boundaryTransitionCount_eq_classical_card (N : ℕ) (S : Finset (Fin N)) :
    boundaryTransitionCount N S =
      (by classical
       exact (Finset.univ.filter fun x : Fin N ↦ x ∈ S ∧ cycNext N x ∉ S).card) := by
  classical
  change (Finset.univ.filter fun x : Fin N ↦ x ∈ S ∧ cycNext N x ∉ S).card = _; rfl

private lemma boundaryTransitionCount_eq_card_filter (N : ℕ) (S : Finset (Fin N))
    [DecidablePred fun x : Fin N ↦ x ∈ S ∧ cycNext N x ∉ S] :
    boundaryTransitionCount N S =
      (Finset.univ.filter fun x : Fin N ↦ x ∈ S ∧ cycNext N x ∉ S).card := by
  rw [boundaryTransitionCount_eq_classical_card]; congr 1
  exact Finset.filter_congr_decidable Finset.univ (fun x : Fin N ↦ x ∈ S ∧ cycNext N x ∉ S) _

private lemma card_filter_Ico_fin {N a b : ℕ} (hb : b ≤ N) :
    (Finset.univ.filter fun x : Fin N ↦ a ≤ x.val ∧ x.val < b).card = b - a := by
  rw [← Nat.card_Ico a b]
  refine Finset.card_bij (fun x _ ↦ x.val)
    (fun _ hx ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hx).2)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
  rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
  exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩

private lemma card_filter_Ioc_fin {N : ℕ} (S : Finset (Fin N)) {a b : Fin N} (hab : a ≤ b) :
    (S.filter fun y ↦ a.val < y.val ∧ y.val ≤ b.val).card =
      (S.filter fun y ↦ y ≤ b).card - (S.filter fun y ↦ y ≤ a).card := by
  classical
  have hpart : (S.filter fun y ↦ y ≤ b) = (S.filter fun y ↦ y ≤ a) ∪
      (S.filter fun y ↦ a.val < y.val ∧ y.val ≤ b.val) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨hyS, hle⟩ ↦
        if h0 : y ≤ a then Or.inl ⟨hyS, h0⟩ else Or.inr ⟨hyS, not_le.mp h0, hle⟩,
      fun h ↦ h.elim (fun ⟨hyS, h0⟩ ↦ ⟨hyS, le_trans h0 hab⟩) (fun ⟨hyS, _, h1⟩ ↦ ⟨hyS, h1⟩)⟩
  have hdisj : Disjoint (S.filter fun y ↦ y ≤ a) (S.filter fun y ↦ a.val < y.val ∧ y.val ≤ b.val) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ absurd h1 (not_le_of_gt h2.1)
  have hc := congrArg Finset.card hpart; rw [Finset.card_union_of_disjoint hdisj] at hc; omega

private lemma sdiff_eq_of_disjoint_of_card {m n : ℕ} {S T : Finset (Fin (m + n))}
    (hS : S.card = m) (hT : T.card = n) (hdisj : Disjoint S T) : T = Finset.univ \ S := by
  refine Finset.eq_of_subset_of_card_le
    (fun _ hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hdisj hx⟩) ?_
  have hsub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  rw [Finset.card_univ, Fintype.card_fin, hS] at hsub; rw [hT]; omega

private lemma finset_map_finCongr_cancel {N M : ℕ} (h : N = M) (S : Finset (Fin N)) :
    (S.map (finCongr h).toEmbedding).map (finCongr h.symm).toEmbedding = S := by
  rw [Finset.map_map]; convert Finset.map_refl; ext x; simp

private lemma cycNext_finCongr {N M : ℕ} (h : N = M) (x : Fin N) :
    cycNext M (finCongr h x) = finCongr h (cycNext N x) := by subst h; simp

private lemma boundaryTransitionCount_map_finCongr {N M : ℕ} (h : N = M) (S : Finset (Fin N)) :
    boundaryTransitionCount M (S.map (finCongr h).toEmbedding) = boundaryTransitionCount N S := by
  classical
  rw [boundaryTransitionCount_eq_card_filter, boundaryTransitionCount_eq_card_filter]
  refine Finset.card_bij (fun x _ ↦ finCongr h.symm x)
    ?_ (fun _ _ _ _ h1 ↦ (finCongr _).injective h1) ?_
  · intro x hx; rcases Finset.mem_filter.mp hx with ⟨_, hx1, hx2⟩
    rcases Finset.mem_map.mp hx1 with ⟨y, hy, hyx⟩
    have hy_eq : finCongr h.symm x = y := by rw [← hyx]; simp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_eq ▸ hy, fun hnext ↦ hx2 ?_⟩
    rw [cycNext_finCongr h.symm x] at hnext
    exact Finset.mem_map.mpr ⟨finCongr h.symm (cycNext M x), hnext, by simp⟩
  · intro y hy; rcases Finset.mem_filter.mp hy with ⟨_, hy1, hy2⟩
    refine ⟨finCongr h y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_map.mpr ⟨y, hy1, rfl⟩, fun hnext ↦ hy2 ?_⟩, by simp⟩
    rcases Finset.mem_map.mp hnext with ⟨z, hz, hzeq⟩
    rwa [← (finCongr h).injective (hzeq.trans (cycNext_finCongr h y))]

private lemma eq_Ioc_of_upward_closed {a b c : ℕ} {U : Finset ℕ}
    (hsub : U ⊆ Finset.Ioc a b) (hcard : U.card = c) (hc : 1 ≤ c)
    (hup : ∀ x : ℕ, a < x → x < b → x ∈ U → x + 1 ∈ U) : U = Finset.Ioc (b - c) b := by
  have hle_ab : c ≤ b - a := by
    calc c = U.card := hcard.symm
      _ ≤ (Finset.Ioc a b).card := Finset.card_le_card hsub
      _ = b - a := Nat.card_Ioc a b
  have hU_sub : U ⊆ Finset.Ioc (b - c) b := by
    intro x hx; have hmem := Finset.mem_Ioc.mp (hsub hx); rw [Finset.mem_Ioc]
    refine ⟨?_, hmem.2⟩; by_contra hle
    have hall : ∀ y : ℕ, x ≤ y → y ≤ b → y ∈ U := by
      intro y hxy hyb; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
      induction d with
      | zero => simpa using hx
      | succ d ih =>
        simpa [Nat.add_assoc] using hup (x + d) (by omega) (by omega) (ih (by omega) (by omega))
    have hcard_ge := Finset.card_le_card (show Finset.Ioc (x - 1) b ⊆ U from fun y hy ↦ by
      rcases Finset.mem_Ioc.mp hy with ⟨h1, h2⟩; exact hall y (by omega) h2)
    rw [Nat.card_Ioc, hcard] at hcard_ge; omega
  refine Finset.eq_of_subset_of_card_le hU_sub ?_; rw [Nat.card_Ioc, hcard]; omega

private abbrev ZeroMemSubset (m n i : ℕ) (hmn : 0 < m + n) : Type :=
  { S : Finset (Fin (m + n)) // S.card = m ∧ boundaryTransitionCount (m + n) S = i ∧ ⟨0, hmn⟩ ∈ S }

private abbrev IndexPair (m n i : ℕ) : Type :=
  (Finset.Icc 1 m).powersetCard i × (Finset.Icc 1 (n - 1)).powersetCard (i - 1)

private noncomputable def exitSet (N : ℕ) (S : Finset (Fin N)) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun x : Fin N ↦ x ∈ S ∧ cycNext N x ∉ S

private lemma mem_exitSet_iff {N : ℕ} (S : Finset (Fin N)) (x : Fin N) :
    x ∈ exitSet N S ↔ x ∈ S ∧ cycNext N x ∉ S := by
  classical
  dsimp only [exitSet]; simp

private lemma card_exitSet_eq (N : ℕ) (S : Finset (Fin N)) :
    (exitSet N S).card = boundaryTransitionCount N S := by
  classical
  dsimp only [exitSet]; rw [boundaryTransitionCount_eq_card_filter]

private noncomputable def sRank {N : ℕ} (S : Finset (Fin N)) (e : Fin N) : ℕ := by
  classical
  exact (S.filter fun x ↦ x ≤ e).card

private noncomputable def tRank {N : ℕ} (S : Finset (Fin N)) (e : Fin N) : ℕ := by
  classical
  exact ((Finset.univ \ S).filter fun x ↦ x ≤ e).card

private lemma sRank_add_tRank {N : ℕ} (S : Finset (Fin N)) (e : Fin N) :
    sRank S e + tRank S e = e.val + 1 := by
  classical
  dsimp only [sRank, tRank]
  have hpart : (Finset.univ.filter fun x : Fin N ↦ x ≤ e) =
      (S.filter fun x ↦ x ≤ e) ∪ ((Finset.univ \ S).filter fun x ↦ x ≤ e) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_sdiff]; by_cases hx : x ∈ S <;> simp [hx]
  have hdisj : Disjoint (S.filter fun x ↦ x ≤ e) ((Finset.univ \ S).filter fun x ↦ x ≤ e) :=
    Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).2 (Finset.mem_filter.mp hx1).1
  have hcard : (Finset.univ.filter fun x : Fin N ↦ x ≤ e).card = e.val + 1 := by
    have heq : (Finset.univ.filter fun x : Fin N ↦ x ≤ e) =
        (Finset.univ.filter fun x : Fin N ↦ 0 ≤ x.val ∧ x.val < e.val + 1) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    rw [heq, card_filter_Ico_fin (by have := e.isLt; omega), Nat.sub_zero]
  rw [← hcard, hpart, Finset.card_union_of_disjoint hdisj]

private lemma exitSet_spec {N : ℕ} {S : Finset (Fin N)} (h0 : ∃ h : 0 < N, ⟨0, h⟩ ∈ S)
    {e : Fin N} (he : e ∈ exitSet N S) :
    e ∈ S ∧ e.val + 1 < N ∧ ∀ h : e.val + 1 < N, ⟨e.val + 1, h⟩ ∉ S := by
  rcases (mem_exitSet_iff S e).mp he with ⟨heS, hnext⟩
  rcases h0 with ⟨hN, h0S⟩; have helt := e.isLt
  have hlt : e.val + 1 < N := by
    by_contra hge
    rw [show cycNext N e = ⟨0, hN⟩ from
      Fin.ext (by rw [cycNext_def]; dsimp only; rw [show e.val + 1 = N by omega, Nat.mod_self])]
      at hnext
    exact hnext h0S
  refine ⟨heS, hlt, fun h hmem ↦ ?_⟩
  rw [show cycNext N e = ⟨e.val + 1, h⟩ from
    Fin.ext (by rw [cycNext_def]; exact Nat.mod_eq_of_lt h)] at hnext
  exact hnext hmem

private lemma sRank_lt_of_exitSet {N : ℕ} {S : Finset (Fin N)} (h0 : ∃ h : 0 < N, ⟨0, h⟩ ∈ S)
    {e₁ e₂ : Fin N} (he₂ : e₂ ∈ exitSet N S) (hlt : e₁ < e₂) : sRank S e₁ < sRank S e₂ := by
  classical
  have he₂S := (exitSet_spec h0 he₂).1; dsimp only [sRank]
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ not_le_of_gt hlt
    (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨he₂S, le_rfl⟩))).2⟩
  rcases Finset.mem_filter.mp hx with ⟨hxS, hxle⟩
  exact Finset.mem_filter.mpr ⟨hxS, le_trans hxle (le_of_lt hlt)⟩

private lemma tRank_lt_of_exitSet {N : ℕ} {S : Finset (Fin N)} (h0 : ∃ h : 0 < N, ⟨0, h⟩ ∈ S)
    {e₁ e₂ : Fin N} (he₁ : e₁ ∈ exitSet N S) (hlt : e₁ < e₂) : tRank S e₁ < tRank S e₂ := by
  classical
  rcases exitSet_spec h0 he₁ with ⟨_, he₁_lt, he₁_not⟩
  have hyT : (⟨e₁.val + 1, he₁_lt⟩ : Fin N) ∈ Finset.univ \ S :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he₁_not he₁_lt⟩
  dsimp only [tRank]
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · rcases Finset.mem_filter.mp hx with ⟨hxT, hxle⟩
    exact Finset.mem_filter.mpr ⟨hxT, le_trans hxle (le_of_lt hlt)⟩
  · have hle := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hyT, Fin.mk_le_mk.mpr hlt⟩))).2
    rw [Fin.le_def] at hle; dsimp only at hle; exact absurd hle (not_le_of_gt (Nat.lt_succ_self _))

private noncomputable def toIndexPair {m n i : ℕ} (hi1 : 1 ≤ i)
    (hmn : 0 < m + n) (Z : ZeroMemSubset m n i hmn) : IndexPair m n i :=
  let E := exitSet (m + n) Z.1
  have hE_card : E.card = i := (card_exitSet_eq (m + n) Z.1).trans Z.2.2.1
  have hE_ne : E.Nonempty := Finset.card_pos.mp (hE_card.symm ▸ hi1)
  have h0' : ∃ h : 0 < m + n, ⟨0, h⟩ ∈ Z.1 := ⟨hmn, Z.2.2.2⟩
  ⟨⟨E.image (sRank Z.1), Finset.mem_powersetCard.mpr ⟨fun a ha ↦ by
      rcases Finset.mem_image.mp ha with ⟨e, he, rfl⟩; rw [Finset.mem_Icc]; dsimp only [sRank]
      exact ⟨Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨(exitSet_spec h0' he).1, le_rfl⟩⟩,
        (Finset.card_filter_le _ _).trans_eq Z.2.1⟩,
    by rw [Finset.card_image_of_injOn (fun e₁ _ e₂ he₂ heq ↦ by
            by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact absurd heq (ne_of_lt (sRank_lt_of_exitSet h0' he₂ hlt))
            · exact absurd heq (ne_of_gt (sRank_lt_of_exitSet h0' ‹e₁ ∈ E› hgt))), hE_card]⟩⟩,
   ⟨(E.erase (E.min' hE_ne)).image (tRank Z.1), Finset.mem_powersetCard.mpr ⟨fun b hb ↦ by
      classical
      rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
      rcases Finset.mem_erase.mp he with ⟨hne0, heE⟩; rw [Finset.mem_Icc]
      have hlt_t := tRank_lt_of_exitSet h0' (Finset.min'_mem E hE_ne)
        (lt_of_le_of_ne (Finset.min'_le E e heE) (Ne.symm hne0))
      rcases exitSet_spec h0' (Finset.max'_mem E hE_ne) with ⟨_, hmax_lt, hmax_not⟩
      let y_max : Fin (m + n) := ⟨(E.max' hE_ne).val + 1, hmax_lt⟩
      have hsub_erase :
          ((Finset.univ \ Z.1).filter fun x ↦ x ≤ e) ⊆ (Finset.univ \ Z.1).erase y_max := by
        intro x hx; refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_filter.mp hx).1⟩
        rintro rfl; have h3 := le_trans (Finset.mem_filter.mp hx).2 (Finset.le_max' E e heE)
        dsimp [y_max] at h3; exact absurd h3 (not_le_of_gt (Nat.lt_succ_self _))
      have hcompl_card : (Finset.univ \ Z.1).card = n := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Z.1)
        rw [Finset.card_univ, Fintype.card_fin, Z.2.1] at h1; omega
      have hcard_le := Finset.card_le_card hsub_erase
      rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmax_not hmax_lt⟩),
        hcompl_card] at hcard_le; exact ⟨by omega, hcard_le⟩,
    by rw [Finset.card_image_of_injOn (fun e₁ he₁ e₂ he₂ heq ↦ by
            have h1 := (Finset.mem_erase.mp he₁).2; have h2 := (Finset.mem_erase.mp he₂).2
            by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact absurd heq (ne_of_lt (tRank_lt_of_exitSet h0' h1 hlt))
            · exact absurd heq (ne_of_gt (tRank_lt_of_exitSet h0' h2 hgt))),
          Finset.card_erase_of_mem (Finset.min'_mem E hE_ne), hE_card]⟩⟩⟩

private def sSeq (m : ℕ) {i : ℕ} (A : Finset ℕ) (hA : A.card = i) (r : ℕ) : ℕ :=
  if hr0 : r = 0 then 0 else if hri : r ≤ i then (A.orderEmbOfFin hA) ⟨r - 1, by omega⟩ else m

private def tSeq (n : ℕ) {i : ℕ} (B : Finset ℕ) (hB : B.card = i - 1) (r : ℕ) : ℕ :=
  if hr0 : r = 0 then 0 else if hri : r ≤ i - 1 then (B.orderEmbOfFin hB) ⟨r - 1, by omega⟩ else n

private lemma sSeq_bounds {m i : ℕ} {A : Finset ℕ} (hA_sub : A ⊆ Finset.Icc 1 m)
    (hA : A.card = i) (hi1 : 1 ≤ i) :
    sSeq m A hA 0 = 0 ∧ sSeq m A hA (i + 1) = m ∧
    (∀ r < i, sSeq m A hA r < sSeq m A hA (r + 1)) ∧ sSeq m A hA i ≤ m := by
  refine ⟨by simp [sSeq], by simp [sSeq, show ¬ i + 1 ≤ i by omega], ?_, ?_⟩
  · intro r hr; by_cases hr0 : r = 0
    · subst hr0; have h1 := (Finset.mem_Icc.mp (hA_sub (A.orderEmbOfFin_mem hA ⟨0, by omega⟩))).1
      simp only [sSeq, ↓reduceDIte, zero_add, Nat.one_ne_zero, hi1, Nat.sub_self]; omega
    · simp only [sSeq, hr0, show r + 1 ≠ 0 by omega, show r ≤ i by omega,
        show r + 1 ≤ i by omega, ↓reduceDIte]
      exact (A.orderEmbOfFin hA).strictMono (Fin.mk_lt_mk.mpr (by omega))
  · simp only [sSeq, show i ≠ 0 by omega, le_refl, ↓reduceDIte]
    exact (Finset.mem_Icc.mp (hA_sub (A.orderEmbOfFin_mem hA ⟨i - 1, by omega⟩))).2

private lemma tSeq_bounds {n i : ℕ} {B : Finset ℕ} (hB_sub : B ⊆ Finset.Icc 1 (n - 1))
    (hB : B.card = i - 1) (hn : 1 ≤ n) (hi1 : 1 ≤ i) :
    tSeq n B hB 0 = 0 ∧ tSeq n B hB i = n ∧ ∀ r < i, tSeq n B hB r < tSeq n B hB (r + 1) := by
  refine ⟨by simp [tSeq], by simp [tSeq, show i ≠ 0 by omega, show ¬ i ≤ i - 1 by omega], ?_⟩
  intro r hr; by_cases hr0 : r = 0
  · subst hr0; by_cases hi_eq1 : i = 1
    · subst hi_eq1; simp [tSeq]; omega
    · have hmem := Finset.mem_Icc.mp (hB_sub (B.orderEmbOfFin_mem hB ⟨0, by omega⟩))
      simp only [tSeq, ↓reduceDIte, zero_add, Nat.one_ne_zero, show 1 ≤ i - 1 by omega,
        Nat.sub_self]; omega
  · by_cases hlast : r + 1 = i
    · rw [hlast]; simp only [tSeq, hr0, show r ≤ i - 1 by omega, show i ≠ 0 by omega,
        show ¬ i ≤ i - 1 by omega, ↓reduceDIte]
      have hmem := Finset.mem_Icc.mp (hB_sub (B.orderEmbOfFin_mem hB ⟨r - 1, by omega⟩)); omega
    · simp only [tSeq, hr0, show r + 1 ≠ 0 by omega, show r ≤ i - 1 by omega,
        show r + 1 ≤ i - 1 by omega, ↓reduceDIte]
      exact (B.orderEmbOfFin hB).strictMono (Fin.mk_lt_mk.mpr (by omega))

private lemma sSeq_mono {m i : ℕ} {A : Finset ℕ} (hA_sub : A ⊆ Finset.Icc 1 m)
    (hA : A.card = i) (hi1 : 1 ≤ i) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ i + 1) :
    sSeq m A hA a ≤ sSeq m A hA b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega); rw [show a + (d + 1) = a + d + 1 by omega]
    by_cases hlast : a + d = i
    · rw [hlast] at h1 ⊢; rw [(sSeq_bounds hA_sub hA hi1).2.1]
      have := (sSeq_bounds hA_sub hA hi1).2.2.2; omega
    · have := le_of_lt ((sSeq_bounds hA_sub hA hi1).2.2.1 (a + d) (by omega)); omega

private lemma tSeq_mono {n i : ℕ} {B : Finset ℕ} (hB_sub : B ⊆ Finset.Icc 1 (n - 1))
    (hB : B.card = i - 1) (hn : 1 ≤ n) (hi1 : 1 ≤ i) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ i) :
    tSeq n B hB a ≤ tSeq n B hB b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega); rw [show a + (d + 1) = a + d + 1 by omega]
    have := le_of_lt ((tSeq_bounds hB_sub hB hn hi1).2.2 (a + d) (by omega)); omega

private noncomputable def indexBlock {m n i : ℕ} (P : IndexPair m n i) (r : ℕ) :
    Finset (Fin (m + n)) := by
  classical
  have hA := (Finset.mem_powersetCard.mp P.1.2).2; have hB := (Finset.mem_powersetCard.mp P.2.2).2
  exact Finset.univ.filter fun x : Fin (m + n) ↦
    sSeq m P.1.1 hA r + tSeq n P.2.1 hB r ≤ x.val ∧
    x.val < sSeq m P.1.1 hA (r + 1) + tSeq n P.2.1 hB r

private noncomputable def setOfIndexPair {m n i : ℕ} (P : IndexPair m n i) :
    Finset (Fin (m + n)) := (Finset.range (i + 1)).biUnion (indexBlock P)

private lemma mem_setOfIndexPair_iff {m n i : ℕ} (P : IndexPair m n i) (x : Fin (m + n)) :
    x ∈ setOfIndexPair P ↔
      ∃ r ≤ i, sSeq m P.1.1 (Finset.mem_powersetCard.mp P.1.2).2 r +
                 tSeq n P.2.1 (Finset.mem_powersetCard.mp P.2.2).2 r ≤ x.val ∧
               x.val < sSeq m P.1.1 (Finset.mem_powersetCard.mp P.1.2).2 (r + 1) +
                 tSeq n P.2.1 (Finset.mem_powersetCard.mp P.2.2).2 r := by
  classical
  rw [setOfIndexPair, Finset.mem_biUnion]; simp only [Finset.mem_range]
  refine ⟨fun ⟨r, hr, hx⟩ ↦ ?_, fun ⟨r, hr, hx⟩ ↦ ⟨r, by omega, ?_⟩⟩
  · rw [indexBlock, Finset.mem_filter] at hx; exact ⟨r, by omega, hx.2⟩
  · rw [indexBlock, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hx⟩

private lemma indexBlock_disjoint_and_sum {m n i : ℕ} (hn : 1 ≤ n) (hi1 : 1 ≤ i)
    (P : IndexPair m n i) :
    let hA := (Finset.mem_powersetCard.mp P.1.2).2
    Set.PairwiseDisjoint (Finset.range (i + 1) : Set ℕ) (indexBlock P) ∧
    ∀ k ≤ i, ((Finset.range (k + 1)).biUnion (indexBlock P)).card = sSeq m P.1.1 hA (k + 1) := by
  classical
  intro hA
  obtain ⟨hA_sub, _⟩ := Finset.mem_powersetCard.mp P.1.2
  obtain ⟨hB_sub, hB⟩ := Finset.mem_powersetCard.mp P.2.2
  obtain ⟨hs0, hsi1, _, _⟩ := sSeq_bounds hA_sub hA hi1
  obtain ⟨_, hti, _⟩ := tSeq_bounds hB_sub hB hn hi1
  have hsm := sSeq_mono hA_sub hA hi1; have htm := tSeq_mono hB_sub hB hn hi1
  have hdisj : Set.PairwiseDisjoint (Finset.range (i + 1) : Set ℕ) (indexBlock P) := by
    intro r₁ hr₁ r₂ hr₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro x hx1 hx2
    rw [indexBlock, Finset.mem_filter] at hx1 hx2
    have hr1 := Finset.mem_range.mp hr₁; have hr2 := Finset.mem_range.mp hr₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hsm (r₁ + 1) r₂ (by omega) (by omega)
      have := htm r₁ r₂ (le_of_lt hlt) (by omega); omega
    · have := hsm (r₂ + 1) r₁ (by omega) (by omega)
      have := htm r₂ r₁ (le_of_lt hgt) (by omega); omega
  refine ⟨hdisj, fun k hk ↦ ?_⟩
  rw [Finset.card_biUnion (hdisj.subset fun q hq ↦
    Finset.mem_range.mpr (by have := Finset.mem_range.mp hq; omega))]
  induction k with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, indexBlock]
    have := (hsm 1 (i + 1) (by omega) (le_refl _)).trans_eq hsi1
    have := (htm 0 i (Nat.zero_le _) (le_refl _)).trans_eq hti
    rw [card_filter_Ico_fin (by omega), hs0]; omega
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (by omega), indexBlock, show k + 1 + 1 = k + 2 by omega]
    have := (hsm (k + 2) (i + 1) (by omega) (le_refl _)).trans_eq hsi1
    have := (htm (k + 1) i (by omega) (le_refl _)).trans_eq hti
    have := hsm (k + 1) (k + 2) (by omega) (by omega)
    rw [card_filter_Ico_fin (by omega)]; omega

private lemma setOfIndexPair_spec {m n i : ℕ} (hn : 1 ≤ n) (hi1 : 1 ≤ i) (hmn : 0 < m + n)
    (P : IndexPair m n i) :
    (setOfIndexPair P).card = m ∧ boundaryTransitionCount (m + n) (setOfIndexPair P) = i ∧
    ⟨0, hmn⟩ ∈ setOfIndexPair P ∧
    let hA := (Finset.mem_powersetCard.mp P.1.2).2
    let hB := (Finset.mem_powersetCard.mp P.2.2).2
    have hle : ∀ r < i, sSeq m P.1.1 hA (r + 1) + tSeq n P.2.1 hB r - 1 < m + n := fun r hr ↦ by
      obtain ⟨hA_sub, _⟩ := Finset.mem_powersetCard.mp P.1.2
      obtain ⟨hB_sub, _⟩ := Finset.mem_powersetCard.mp P.2.2
      have := (sSeq_mono hA_sub hA hi1 (r + 1) (i + 1) (by omega) (le_refl _)).trans_eq
        (sSeq_bounds hA_sub hA hi1).2.1
      have := (tSeq_mono hB_sub hB hn hi1 r i (by omega) (le_refl _)).trans_eq
        (tSeq_bounds hB_sub hB hn hi1).2.1; omega
    exitSet (m + n) (setOfIndexPair P) = (Finset.range i).image fun r ↦
      if hr : r < i then ⟨sSeq m P.1.1 hA (r + 1) + tSeq n P.2.1 hB r - 1, hle r hr⟩
      else ⟨0, hmn⟩ := by
  classical
  obtain ⟨hA_sub, hA⟩ := Finset.mem_powersetCard.mp P.1.2
  obtain ⟨hB_sub, hB⟩ := Finset.mem_powersetCard.mp P.2.2
  obtain ⟨hs0, hsi1, hs_lt, _⟩ := sSeq_bounds hA_sub hA hi1
  obtain ⟨ht0, hti, ht_lt⟩ := tSeq_bounds hB_sub hB hn hi1
  have hsm := sSeq_mono hA_sub hA hi1; have htm := tSeq_mono hB_sub hB hn hi1
  have hS_card : (setOfIndexPair P).card = m := by
    rw [setOfIndexPair, (indexBlock_disjoint_and_sum hn hi1 P).2 i (le_refl _), hsi1]
  have h0_mem : ⟨0, hmn⟩ ∈ setOfIndexPair P := by
    rw [mem_setOfIndexPair_iff]; have hs1 := hs_lt 0 hi1; rw [hs0, zero_add] at hs1
    exact ⟨0, Nat.zero_le _, by simp [hs0, ht0], by dsimp only; simp [ht0]; omega⟩
  have hle : ∀ r < i, sSeq m P.1.1 hA (r + 1) + tSeq n P.2.1 hB r - 1 < m + n := fun r hr ↦ by
    have := (hsm (r + 1) (i + 1) (by omega) (le_refl _)).trans_eq hsi1
    have := (htm r i (by omega) (le_refl _)).trans_eq hti; omega
  have hexit_eq : exitSet (m + n) (setOfIndexPair P) = (Finset.range i).image fun r ↦
      if hr : r < i then ⟨sSeq m P.1.1 hA (r + 1) + tSeq n P.2.1 hB r - 1, hle r hr⟩
      else ⟨0, hmn⟩ := by
    ext x; rw [mem_exitSet_iff]; simp only [Finset.mem_image, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨hxS, hnext⟩
      rcases (mem_setOfIndexPair_iff P x).mp hxS with ⟨r, hr, hlo, hhi⟩
      by_cases hlast : x.val + 1 = sSeq m P.1.1 hA (r + 1) + tSeq n P.2.1 hB r
      · by_cases hri : r = i
        · subst hri; rw [hsi1, hti] at hlast
          rw [show cycNext (m + n) x = ⟨0, hmn⟩ from
            Fin.ext (by rw [cycNext_def]; dsimp only; rw [hlast, Nat.mod_self])] at hnext
          exact absurd h0_mem hnext
        · refine ⟨r, by omega, ?_⟩
          simp only [show r < i by omega, ↓reduceDIte]; exact Fin.ext (by dsimp only; omega)
      · exfalso
        have hle_end : x.val + 1 < m + n := by
          have := (hsm (r + 1) (i + 1) (by omega) (le_refl _)).trans_eq hsi1
          have := (htm r i (by omega) (le_refl _)).trans_eq hti; omega
        rw [show cycNext (m + n) x = ⟨x.val + 1, hle_end⟩ from
              Fin.ext (by rw [cycNext_def]; exact Nat.mod_eq_of_lt hle_end),
            mem_setOfIndexPair_iff] at hnext
        exact hnext ⟨r, hr, by dsimp only; omega, by dsimp only; omega⟩
    · rintro ⟨r, hr, rfl⟩; simp only [hr, ↓reduceDIte]
      have hsl := hs_lt r hr; have htl := ht_lt r hr
      have hle_end : sSeq m P.1.1 hA (r + 1) + tSeq n P.2.1 hB r < m + n := by
        have := (hsm (r + 1) (i + 1) (by omega) (le_refl _)).trans_eq hsi1
        have := (htm (r + 1) i (by omega) (le_refl _)).trans_eq hti; omega
      refine ⟨(mem_setOfIndexPair_iff P _).mpr
        ⟨r, by omega, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
      have hcyc : cycNext (m + n) ⟨sSeq m P.1.1 hA (r + 1) + tSeq n P.2.1 hB r - 1, hle r hr⟩ =
          ⟨sSeq m P.1.1 hA (r + 1) + tSeq n P.2.1 hB r, hle_end⟩ := by
        apply Fin.ext; rw [cycNext_def]; dsimp only
        rw [show sSeq m P.1.1 hA (r + 1) + tSeq n P.2.1 hB r - 1 + 1 =
          sSeq m P.1.1 hA (r + 1) + tSeq n P.2.1 hB r by omega]
        exact Nat.mod_eq_of_lt hle_end
      rw [hcyc, mem_setOfIndexPair_iff]; rintro ⟨q, hq, hq1, hq2⟩; dsimp only at hq1 hq2
      rcases le_or_gt q r with hqr | hqr
      · have := hsm (q + 1) (r + 1) (by omega) (by omega)
        have := htm q r hqr (by omega); omega
      · have := hsm (r + 1) q (by omega) (by omega)
        have := htm (r + 1) q (by omega) hq; omega
  have hE_card : boundaryTransitionCount (m + n) (setOfIndexPair P) = i := by
    rw [← card_exitSet_eq, hexit_eq, Finset.card_image_of_injOn, Finset.card_range]
    intro r₁ hr₁ r₂ hr₂ h
    have hr1 := Finset.mem_range.mp hr₁; have hr2 := Finset.mem_range.mp hr₂
    simp only [hr1, hr2, ↓reduceDIte] at h
    have hv := congrArg Fin.val h; dsimp only at hv
    have := hs_lt r₁ hr1; have := hs_lt r₂ hr2
    rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
    · have := hsm (r₁ + 1) r₂ (by omega) (by omega)
      have := htm r₁ r₂ (le_of_lt hlt) (by omega); omega
    · exact heq
    · have := hsm (r₂ + 1) r₁ (by omega) (by omega)
      have := htm r₂ r₁ (le_of_lt hgt) (by omega); omega
  exact ⟨hS_card, hE_card, h0_mem, hexit_eq⟩

private noncomputable def ofIndexPair {m n i : ℕ} (hn : 1 ≤ n) (hi1 : 1 ≤ i) (hmn : 0 < m + n)
    (P : IndexPair m n i) : ZeroMemSubset m n i hmn :=
  let h := setOfIndexPair_spec hn hi1 hmn P; ⟨setOfIndexPair P, h.1, h.2.1, h.2.2.1⟩

private lemma toIndexPair_ofIndexPair {m n i : ℕ} (hn : 1 ≤ n) (hi1 : 1 ≤ i) (hmn : 0 < m + n)
    (P : IndexPair m n i) : toIndexPair hi1 hmn (ofIndexPair hn hi1 hmn P) = P := by
  classical
  obtain ⟨hA_sub, hA⟩ := Finset.mem_powersetCard.mp P.1.2
  obtain ⟨hB_sub, hB⟩ := Finset.mem_powersetCard.mp P.2.2
  obtain ⟨hs0, hsi1, hs_lt, _⟩ := sSeq_bounds hA_sub hA hi1
  obtain ⟨ht0, hti, _⟩ := tSeq_bounds hB_sub hB hn hi1
  have hsm := sSeq_mono hA_sub hA hi1; have htm := tSeq_mono hB_sub hB hn hi1
  let eFn : ℕ → Fin (m + n) := fun r ↦
    if hr : r < i then
      ⟨sSeq m P.1.1 hA (r + 1) + tSeq n P.2.1 hB r - 1, by
        have := (hsm (r + 1) (i + 1) (by omega) (le_refl _)).trans_eq hsi1
        have := (htm r i (by omega) (le_refl _)).trans_eq hti; omega⟩
    else ⟨0, hmn⟩
  have heFn_eq : ∀ r < i, (eFn r).val = sSeq m P.1.1 hA (r + 1) + tSeq n P.2.1 hB r - 1 :=
    fun r hr ↦ by simp only [eFn, hr, ↓reduceDIte]
  have hE_eq : exitSet (m + n) (setOfIndexPair P) = (Finset.range i).image eFn := by
    rw [(setOfIndexPair_spec hn hi1 hmn P).2.2.2]
  have heFn_lt : ∀ r₁ r₂ : ℕ, r₁ < r₂ → r₂ < i → eFn r₁ < eFn r₂ := fun r₁ r₂ hlt hr₂ ↦ by
    rw [Fin.lt_def, heFn_eq r₁ (by omega), heFn_eq r₂ hr₂]
    have := hs_lt r₁ (by omega); have := hs_lt r₂ hr₂
    have := hsm (r₁ + 1) r₂ (by omega) (by omega)
    have := htm r₁ r₂ (le_of_lt hlt) (by omega); omega
  have hsRank_e : ∀ r < i, sRank (setOfIndexPair P) (eFn r) = sSeq m P.1.1 hA (r + 1) := by
    intro r hr; dsimp only [sRank]
    have hfilt : ((setOfIndexPair P).filter fun x ↦ x ≤ eFn r) =
        (Finset.range (r + 1)).biUnion (indexBlock P) := by
      ext x; rw [Finset.mem_filter, mem_setOfIndexPair_iff, Finset.mem_biUnion]
      simp only [Finset.mem_range, indexBlock, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨q, hq, hq1, hq2⟩, hxle⟩
        have hxle' : x.val ≤ (eFn r).val := hxle; rw [heFn_eq r hr] at hxle'; have := hs_lt r hr
        have hqr : q ≤ r := by
          by_contra hgt; have := hsm (r + 1) q (by omega) (by omega)
          have := htm r q (by omega) hq; omega
        exact ⟨q, by omega, hq1, hq2⟩
      · rintro ⟨q, hq, hq1, hq2⟩
        have := hsm (q + 1) (r + 1) (by omega) (by omega); have := htm q r (by omega) (by omega)
        refine ⟨⟨q, by omega, hq1, hq2⟩, ?_⟩; rw [Fin.le_def, heFn_eq r hr]; omega
    rw [hfilt, (indexBlock_disjoint_and_sum hn hi1 P).2 r (by omega)]
  have htRank_e : ∀ r < i, tRank (setOfIndexPair P) (eFn r) = tSeq n P.2.1 hB r := by
    intro r hr; have hsum := sRank_add_tRank (setOfIndexPair P) (eFn r)
    rw [hsRank_e r hr, heFn_eq r hr] at hsum; have := hs_lt r hr; omega
  ext1
  · ext a; dsimp only [toIndexPair, ofIndexPair]; rw [hE_eq, Finset.mem_image]
    refine ⟨fun ⟨e, he, hreq⟩ ↦ ?_, fun ha ↦ ?_⟩
    · rcases Finset.mem_image.mp he with ⟨r, hr, rfl⟩; have hr' := Finset.mem_range.mp hr
      rw [← hreq, hsRank_e r hr']; simp only [sSeq, show r + 1 ≠ 0 by omega,
        show r + 1 ≤ i by omega, ↓reduceDIte, Nat.add_sub_cancel]
      exact P.1.1.orderEmbOfFin_mem hA ⟨r, hr'⟩
    · rcases (P.1.1.range_orderEmbOfFin hA ▸ ha : a ∈ Set.range (P.1.1.orderEmbOfFin hA)) with
        ⟨⟨r, hr⟩, rfl⟩
      refine ⟨eFn r, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hr), ?_⟩
      rw [hsRank_e r hr]; simp only [sSeq, show r + 1 ≠ 0 by omega,
        show r + 1 ≤ i by omega, ↓reduceDIte, Nat.add_sub_cancel]
  · ext b; dsimp only [toIndexPair, ofIndexPair]
    have hE_ne : (exitSet (m + n) (setOfIndexPair P)).Nonempty :=
      ⟨eFn 0, by rw [hE_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi1)⟩
    have hmin_eq : (exitSet (m + n) (setOfIndexPair P)).min' hE_ne = eFn 0 := by
      apply le_antisymm
      · exact Finset.min'_le _ (eFn 0)
          (by rw [hE_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi1))
      · have hmin_mem : (exitSet (m + n) (setOfIndexPair P)).min' hE_ne ∈
            (Finset.range i).image eFn :=
          hE_eq ▸ Finset.min'_mem (exitSet (m + n) (setOfIndexPair P)) hE_ne
        rcases Finset.mem_image.mp hmin_mem with ⟨r, hr, hreq⟩
        rw [← hreq]; rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · exact le_rfl
        · exact le_of_lt (heFn_lt 0 r hrpos (Finset.mem_range.mp hr))
    rw [hmin_eq, hE_eq, Finset.mem_image]
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨e, ⟨hne0, r, hr, heq⟩, hreq⟩ ↦ ?_, fun hb ↦ ?_⟩
    · subst heq; have hrpos : 1 ≤ r := by by_contra h0; apply hne0; congr 1; omega
      rw [← hreq, htRank_e r hr]; simp only [tSeq, show r ≠ 0 by omega,
        show r ≤ i - 1 by omega, ↓reduceDIte]; exact P.2.1.orderEmbOfFin_mem hB ⟨r - 1, by omega⟩
    · rcases (P.2.1.range_orderEmbOfFin hB ▸ hb : b ∈ Set.range (P.2.1.orderEmbOfFin hB)) with
        ⟨⟨r, hr⟩, rfl⟩
      refine ⟨eFn (r + 1),
        ⟨ne_of_gt (heFn_lt 0 (r + 1) (by omega) (by omega)), r + 1, by omega, rfl⟩, ?_⟩
      rw [htRank_e (r + 1) (by omega)]; simp only [tSeq, show r + 1 ≠ 0 by omega,
        show r + 1 ≤ i - 1 by omega, ↓reduceDIte, Nat.add_sub_cancel]

private lemma no_exit_before_min_exit {N i : ℕ} {S : Finset (Fin N)}
    (h0 : ∃ h : 0 < N, ⟨0, h⟩ ∈ S) (hi1 : 1 ≤ i) (hE_card : (exitSet N S).card = i) :
    ∀ k ≤ ((exitSet N S).orderEmbOfFin hE_card ⟨0, by omega⟩).val,
      ∀ hk : k < N, ⟨k, hk⟩ ∈ S := by
  classical
  rcases h0 with ⟨hN, h0S⟩; set E := exitSet N S
  set eOrd : Fin i ↪o Fin N := E.orderEmbOfFin hE_card
  intro k; induction k with
  | zero => intro _ _; exact h0S
  | succ k ih =>
    intro hk hk_lt; have hkS := ih (by omega) (by omega); by_contra hnot
    have hex : ⟨k, by omega⟩ ∈ E := by
      rw [mem_exitSet_iff]; refine ⟨hkS, ?_⟩
      rw [show cycNext N ⟨k, by omega⟩ = ⟨k + 1, hk_lt⟩ from
        Fin.ext (by rw [cycNext_def]; exact Nat.mod_eq_of_lt hk_lt)]; exact hnot
    have hmem_range : (⟨k, by omega⟩ : Fin N) ∈ Set.range eOrd := by
      dsimp only [eOrd]; rwa [E.range_orderEmbOfFin hE_card]
    rcases hmem_range with ⟨q, hq⟩
    have hle := eOrd.monotone (show (⟨0, by omega⟩ : Fin i) ≤ q from
      Fin.mk_le_mk.mpr (Nat.zero_le _))
    rw [hq, Fin.le_def] at hle; dsimp only at hle; omega

private lemma toIndexPair_ord_spec {m n i : ℕ} (hi1 : 1 ≤ i) (hmn : 0 < m + n)
    (Z : ZeroMemSubset m n i hmn) :
    let P := toIndexPair hi1 hmn Z
    let hA := (Finset.mem_powersetCard.mp P.1.2).2
    let hB := (Finset.mem_powersetCard.mp P.2.2).2
    have hE_card : (exitSet (m + n) Z.1).card = i := (card_exitSet_eq (m + n) Z.1).trans Z.2.2.1
    let eOrd : Fin i ↪o Fin (m + n) := (exitSet (m + n) Z.1).orderEmbOfFin hE_card
    (∀ r : Fin i, (P.1.1.orderEmbOfFin hA) r = sRank Z.1 (eOrd r)) ∧
    (∀ r : Fin (i - 1), (P.2.1.orderEmbOfFin hB) r = tRank Z.1 (eOrd ⟨r.val + 1, by omega⟩)) ∧
    (∀ (r : ℕ) (hr : r < i),
      sSeq m P.1.1 hA (r + 1) + tSeq n P.2.1 hB r = (eOrd ⟨r, hr⟩).val + 1) := by
  classical
  intro P hA hB hE_card eOrd; let S := Z.1; let E := exitSet (m + n) S
  have h0' : ∃ h : 0 < m + n, ⟨0, h⟩ ∈ S := ⟨hmn, Z.2.2.2⟩
  have hA_ord : ∀ r : Fin i, (P.1.1.orderEmbOfFin hA) r = sRank S (eOrd r) := fun r ↦ by
    have hfun := Finset.orderEmbOfFin_unique hA (fun q : Fin i ↦ by
      change sRank S (eOrd q) ∈ (toIndexPair hi1 hmn Z).1.1; dsimp only [toIndexPair]
      exact Finset.mem_image_of_mem _ (E.orderEmbOfFin_mem hE_card q))
      (fun _ _ hlt ↦ sRank_lt_of_exitSet h0' (E.orderEmbOfFin_mem hE_card _) (eOrd.strictMono hlt))
    exact (congrFun hfun r).symm
  have hB_ord : ∀ r : Fin (i - 1),
      (P.2.1.orderEmbOfFin hB) r = tRank S (eOrd ⟨r.val + 1, by omega⟩) := fun r ↦ by
    have hE_ne : E.Nonempty := Finset.card_pos.mp (hE_card.symm ▸ hi1)
    have hfun := Finset.orderEmbOfFin_unique hB (fun q : Fin (i - 1) ↦ by
      change tRank S (eOrd ⟨q.val + 1, by omega⟩) ∈ (toIndexPair hi1 hmn Z).2.1
      dsimp only [toIndexPair]
      refine Finset.mem_image.mpr ⟨eOrd ⟨q.val + 1, by omega⟩, Finset.mem_erase.mpr ⟨?_,
        E.orderEmbOfFin_mem hE_card _⟩, rfl⟩
      have hmin_eq : E.min' hE_ne = eOrd ⟨0, by omega⟩ := by
        apply le_antisymm (Finset.min'_le _ _ (E.orderEmbOfFin_mem hE_card _))
        rcases (E.range_orderEmbOfFin hE_card ▸ Finset.min'_mem E hE_ne :
          E.min' hE_ne ∈ Set.range eOrd) with ⟨q', hq'⟩
        rw [← hq']; exact eOrd.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
      rw [hmin_eq]; exact ne_of_gt (eOrd.strictMono (Fin.mk_lt_mk.mpr (by omega))))
      (fun _ _ hlt ↦ tRank_lt_of_exitSet h0' (E.orderEmbOfFin_mem hE_card _)
        (eOrd.strictMono (Fin.mk_lt_mk.mpr (by omega))))
    exact (congrFun hfun r).symm
  have htRank_e0 : tRank S (eOrd ⟨0, by omega⟩) = 0 := by
    dsimp only [tRank]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun x hx hle ↦ (Finset.mem_sdiff.mp hx).2
      (no_exit_before_min_exit h0' hi1 hE_card x.val hle x.isLt)
  refine ⟨hA_ord, hB_ord, fun r hr ↦ ?_⟩
  have hs_eq : sSeq m P.1.1 hA (r + 1) = sRank S (eOrd ⟨r, hr⟩) := by
    simp only [sSeq, show r + 1 ≠ 0 by omega, show r + 1 ≤ i by omega,
      ↓reduceDIte, Nat.add_sub_cancel]; exact hA_ord ⟨r, hr⟩
  have ht_eq : tSeq n P.2.1 hB r = tRank S (eOrd ⟨r, hr⟩) := by
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp only [tSeq, ↓reduceDIte]; rw [htRank_e0]
    · simp only [tSeq, show r ≠ 0 by omega, show r ≤ i - 1 by omega, ↓reduceDIte]
      rw [hB_ord ⟨r - 1, by omega⟩]; congr 2; exact Fin.ext (by dsimp; omega)
  rw [hs_eq, ht_eq]; exact sRank_add_tRank S (eOrd ⟨r, hr⟩)

private lemma eq_Ioc_of_no_exit {N a b c : ℕ} {S : Finset (Fin N)}
    (hb : b < N) (hc : 1 ≤ c)
    (hcard : (S.filter fun y : Fin N ↦ a < y.val ∧ y.val ≤ b).card = c)
    (hno : ∀ z : Fin N, a < z.val → z.val < b → z ∉ exitSet N S) :
    ∀ x : Fin N, a < x.val → x.val ≤ b → (x ∈ S ↔ b - c < x.val ∧ x.val ≤ b) := by
  classical
  let U : Finset ℕ := (S.filter fun y : Fin N ↦ a < y.val ∧ y.val ≤ b).image Fin.val
  have hU_card : U.card = c := by rw [Finset.card_image_of_injective _ Fin.val_injective, hcard]
  have hU_sub : U ⊆ Finset.Ioc a b := fun u hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨y, hy, rfl⟩
    exact Finset.mem_Ioc.mpr (Finset.mem_filter.mp hy).2
  have hU_eq : U = Finset.Ioc (b - c) b := by
    refine eq_Ioc_of_upward_closed hU_sub hU_card hc ?_
    intro k hak hkb hkU; rcases Finset.mem_image.mp hkU with ⟨y, hy, rfl⟩
    have hnextS : ⟨y.val + 1, by omega⟩ ∈ S := by
      by_contra hnot; apply hno y hak hkb
      rw [mem_exitSet_iff]; refine ⟨(Finset.mem_filter.mp hy).1, ?_⟩
      rw [show cycNext N y = ⟨y.val + 1, by omega⟩ from
        Fin.ext (by rw [cycNext_def]; exact Nat.mod_eq_of_lt (by omega))]; exact hnot
    exact Finset.mem_image.mpr ⟨⟨y.val + 1, by omega⟩,
      Finset.mem_filter.mpr ⟨hnextS, by dsimp only; omega, by dsimp only; omega⟩, rfl⟩
  intro x hax hxb
  have hx_iff : x ∈ S ↔ x.val ∈ U := by
    dsimp only [U]; rw [Finset.mem_image]
    exact ⟨fun hxS ↦ ⟨x, Finset.mem_filter.mpr ⟨hxS, hax, hxb⟩, rfl⟩,
      fun ⟨y, hy, hyx⟩ ↦ Fin.ext hyx ▸ (Finset.mem_filter.mp hy).1⟩
  rw [hx_iff, hU_eq, Finset.mem_Ioc]

private lemma ofIndexPair_toIndexPair {m n i : ℕ} (hn : 1 ≤ n) (hi1 : 1 ≤ i) (hmn : 0 < m + n)
    (Z : ZeroMemSubset m n i hmn) : ofIndexPair hn hi1 hmn (toIndexPair hi1 hmn Z) = Z := by
  classical
  obtain ⟨hA_ord, _, hend_e⟩ := toIndexPair_ord_spec hi1 hmn Z
  rcases Z with ⟨S, hS, hE_cnt, h0⟩; apply Subtype.ext
  set P := toIndexPair hi1 hmn ⟨S, hS, hE_cnt, h0⟩
  obtain ⟨hA_sub, hA⟩ := Finset.mem_powersetCard.mp P.1.2
  obtain ⟨hB_sub, hB⟩ := Finset.mem_powersetCard.mp P.2.2
  set E := exitSet (m + n) S
  have hE_card : E.card = i := (card_exitSet_eq (m + n) S).trans hE_cnt
  set eOrd : Fin i ↪o Fin (m + n) := E.orderEmbOfFin hE_card
  have h0' : ∃ h : 0 < m + n, ⟨0, h⟩ ∈ S := ⟨hmn, h0⟩; have h0_lt : 0 < i := by omega
  obtain ⟨hs0, hsi1, _, _⟩ := sSeq_bounds hA_sub hA hi1
  obtain ⟨ht0, hti, _⟩ := tSeq_bounds hB_sub hB hn hi1
  have hsm := sSeq_mono hA_sub hA hi1; have htm := tSeq_mono hB_sub hB hn hi1
  let endPt : ℕ → ℕ := fun r ↦ if hr : r < i then (eOrd ⟨r, hr⟩).val + 1 else m + n
  have hendPt_eq : ∀ r ≤ i, sSeq m P.1.1 hA (r + 1) + tSeq n P.2.1 hB r = endPt r := by
    intro r hr; dsimp only [endPt]; split_ifs with hlt
    · exact hend_e r hlt
    · have rfl_r : r = i := by omega
      subst rfl_r; rw [hsi1, hti]
  ext x; change x ∈ setOfIndexPair P ↔ x ∈ S; rw [mem_setOfIndexPair_iff]
  rcases lt_or_ge x.val (endPt 0) with hx0 | hx_ge1
  · simp only [endPt, h0_lt, ↓reduceDIte] at hx0
    refine ⟨fun _ ↦ no_exit_before_min_exit h0' hi1 hE_card x.val (Nat.le_of_lt_succ hx0) x.isLt,
      fun _ ↦ ⟨0, Nat.zero_le _, by simp [hs0, ht0], by
        rw [hendPt_eq 0 (Nat.zero_le _)]; simp only [endPt, h0_lt, ↓reduceDIte]; exact hx0⟩⟩
  · have hex_r : ∃ r < i, endPt r ≤ x.val ∧ x.val < endPt (r + 1) := by
      have hfind : ∀ k ≤ i, x.val < endPt k → ∃ r < i, endPt r ≤ x.val ∧ x.val < endPt (r + 1) := by
        intro k hk hxk; induction k with
        | zero => omega
        | succ k ih =>
          by_cases hlt_k : x.val < endPt k
          · exact ih (by omega) hlt_k
          · exact ⟨k, by omega, by omega, hxk⟩
      exact hfind i (le_refl _) (by simp [endPt])
    rcases hex_r with ⟨r, hr, hlo, hhi⟩
    have hlo_e : (eOrd ⟨r, hr⟩).val < x.val := by
      have : endPt r = (eOrd ⟨r, hr⟩).val + 1 := by simp only [endPt, hr, ↓reduceDIte]
      omega
    have hhi_le : x.val ≤ endPt (r + 1) - 1 := by
      have : 1 ≤ endPt (r + 1) := by dsimp only [endPt]; split_ifs <;> omega
      omega
    have h_end_lt : endPt (r + 1) - 1 < m + n := by
      dsimp only [endPt]; split_ifs with hlt
      · have := (eOrd ⟨r + 1, hlt⟩).isLt; omega
      · omega
    let ub : Fin (m + n) := ⟨endPt (r + 1) - 1, h_end_lt⟩
    have hcard_r : (S.filter fun y : Fin (m + n) ↦
        (eOrd ⟨r, hr⟩).val < y.val ∧ y.val ≤ endPt (r + 1) - 1).card =
        sSeq m P.1.1 hA (r + 2) - sSeq m P.1.1 hA (r + 1) := by
      change (S.filter fun y : Fin (m + n) ↦ (eOrd ⟨r, hr⟩).val < y.val ∧ y.val ≤ ub.val).card = _
      rw [card_filter_Ioc_fin S (Fin.le_def.mpr (by dsimp only [ub]; omega))]
      have hs1 : (S.filter fun y ↦ y ≤ eOrd ⟨r, hr⟩).card = sSeq m P.1.1 hA (r + 1) := by
        simp only [sSeq, show r + 1 ≠ 0 by omega, show r + 1 ≤ i by omega, ↓reduceDIte]
        exact (hA_ord ⟨r, hr⟩).symm
      have hs2 : (S.filter fun y ↦ y ≤ ub).card = sSeq m P.1.1 hA (r + 2) := by
        by_cases hlt : r + 1 < i
        · have heq : ub = eOrd ⟨r + 1, hlt⟩ :=
            Fin.ext (by dsimp only [ub, endPt]; simp only [hlt, ↓reduceDIte]; omega)
          rw [heq]; simp only [sSeq, show r + 2 ≠ 0 by omega, show r + 2 ≤ i by omega,
            ↓reduceDIte]; exact (hA_ord ⟨r + 1, hlt⟩).symm
        · have hall : (S.filter fun y : Fin (m + n) ↦ y ≤ ub) = S := by
            ext y; simp only [Finset.mem_filter, and_iff_left_iff_imp, Fin.le_def]
            intro _; have := y.isLt; dsimp only [ub, endPt]; simp only [hlt, ↓reduceDIte]; omega
          rw [hall, hS, show r + 2 = i + 1 by omega, hsi1]
      rw [hs1, hs2]
    have hno_r : ∀ z : Fin (m + n),
        (eOrd ⟨r, hr⟩).val < z.val → z.val < endPt (r + 1) - 1 → z ∉ exitSet (m + n) S := by
      intro z hz1 hz2 hzE
      have hz_range : z ∈ Set.range eOrd := by
        dsimp only [eOrd]; rwa [E.range_orderEmbOfFin hE_card]
      rcases hz_range with ⟨q, rfl⟩
      have hlt_q : r < q.val := Fin.lt_def.mp (eOrd.lt_iff_lt.mp (Fin.mk_lt_mk.mpr hz1))
      dsimp only [endPt] at hz2; split_ifs at hz2 with hlt
      · have hgt_q : q.val < r + 1 := Fin.lt_def.mp (eOrd.lt_iff_lt.mp
          (show eOrd q < eOrd ⟨r + 1, hlt⟩ from Fin.lt_def.mpr (by omega)))
        omega
      · have := q.isLt; omega
    have hodd1 := hendPt_eq (r + 1) (by omega); rw [show r + 1 + 1 = r + 2 by omega] at hodd1
    have hle_s := hsm (r + 1) (r + 2) (by omega) (by omega)
    by_cases heq_s : sSeq m P.1.1 hA (r + 1) = sSeq m P.1.1 hA (r + 2)
    · have hemp : (S.filter fun y : Fin (m + n) ↦
          (eOrd ⟨r, hr⟩).val < y.val ∧ y.val ≤ endPt (r + 1) - 1) = ∅ :=
        Finset.card_eq_zero.mp (by omega)
      have hxnot : x ∉ S := fun hxS ↦ by
        have hmem : x ∈ S.filter fun y : Fin (m + n) ↦
            (eOrd ⟨r, hr⟩).val < y.val ∧ y.val ≤ endPt (r + 1) - 1 :=
          Finset.mem_filter.mpr ⟨hxS, hlo_e, hhi_le⟩
        rw [hemp] at hmem; exact Finset.notMem_empty x hmem
      simp only [hxnot, iff_false]; rintro ⟨q, hq, hq1, hq2⟩
      rcases lt_trichotomy q (r + 1) with hlt | rfl | hgt
      · have := hsm (q + 1) (r + 1) (by omega) (by omega); have := htm q r (by omega) (by omega)
        rw [← hendPt_eq r (by omega)] at hlo; omega
      · rw [show r + 1 + 1 = r + 2 by omega, ← heq_s] at hq2; omega
      · have := hsm (r + 2) q (by omega) (by omega); have := htm (r + 1) q (by omega) hq; omega
    · rw [eq_Ioc_of_no_exit h_end_lt (by omega) hcard_r hno_r x hlo_e hhi_le]
      refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨r + 1, by omega, by omega,
        by rw [show r + 1 + 1 = r + 2 by omega]; omega⟩⟩
      rintro ⟨q, hq, hq1, hq2⟩
      have hqr : q = r + 1 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hsm (q + 1) (r + 1) (by omega) (by omega); have := htm q r (by omega) (by omega)
          rw [← hendPt_eq r (by omega)] at hlo; omega
        · have := hsm (r + 2) q (by omega) (by omega); have := htm (r + 1) q (by omega) hq; omega
      subst hqr; rw [show r + 1 + 1 = r + 2 by omega] at hq2; omega

private theorem card_zeroMemSubset {m n i : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hi1 : 1 ≤ i) (himin : i ≤ min m n) (hmn : 0 < m + n) :
    Fintype.card (ZeroMemSubset m n i hmn) = m.choose (m - i) * (n - 1).choose (n - i) := by
  have hequiv : ZeroMemSubset m n i hmn ≃ IndexPair m n i :=
    { toFun := toIndexPair hi1 hmn, invFun := ofIndexPair hn hi1 hmn,
      left_inv := ofIndexPair_toIndexPair hn hi1 hmn,
      right_inv := toIndexPair_ofIndexPair hn hi1 hmn }
  rw [Fintype.card_congr hequiv]; dsimp only [IndexPair]
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_powersetCard, Nat.card_Icc, Nat.card_Icc,
      show m + 1 - 1 = m by omega, show n - 1 + 1 - 1 = n - 1 by omega,
      Nat.choose_symm (by omega : i ≤ m),
      show (n - 1).choose (i - 1) = (n - 1).choose (n - i) by
        rw [← show n - 1 - (i - 1) = n - i by omega]; exact (Nat.choose_symm (by omega)).symm]

/-- Enumeration of ordered pairs `(S, T)` of disjoint subsets of `Fin (m + n)` of sizes `m` and
`n` (`m, n ≥ 3`) each having `1 ≤ i ≤ min m n` boundary transitions:
$\binom{m}{m-i}\binom{n-1}{n-i} + \binom{n}{n-i}\binom{m-1}{m-i}$. -/
theorem card_disjointMonotonicCyclePairNE {m n i : ℕ}
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hi1 : 1 ≤ i) (himin : i ≤ min m n) :
    Fintype.card (DisjointMonotonicCyclePairNE m n i) =
      m.choose (m - i) * (n - 1).choose (n - i) +
      n.choose (n - i) * (m - 1).choose (m - i) := by
  classical
  have hmn : 0 < m + n := by omega
  have hnm : 0 < n + m := by omega
  let P0 := ZeroMemSubset m n i hmn; let Q0 := ZeroMemSubset n m i hnm
  have hequiv : DisjointMonotonicCyclePairNE m n i ≃ P0 ⊕ Q0 :=
    { toFun := fun p ↦
        if h0 : ⟨0, hmn⟩ ∈ p.1.1 then Sum.inl ⟨p.1.1, p.2.1, p.2.2.2.2.1, h0⟩
        else Sum.inr ⟨p.1.2.map (finCongr (Nat.add_comm m n)).toEmbedding,
          by rw [Finset.card_map]; exact p.2.2.1,
          by rw [boundaryTransitionCount_map_finCongr]; exact p.2.2.2.2.2,
          by rw [Finset.mem_map]; refine ⟨⟨0, hmn⟩, ?_, by ext; simp⟩
             rw [sdiff_eq_of_disjoint_of_card p.2.1 p.2.2.1 p.2.2.2.1]
             exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0⟩⟩
      invFun := fun s ↦ match s with
        | Sum.inl S => ⟨(S.1, Finset.univ \ S.1), S.2.1,
            by dsimp only; have hsub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S.1)
               rw [Finset.card_univ, Fintype.card_fin, S.2.1] at hsub; omega,
            Finset.disjoint_sdiff, S.2.2.1, by rw [boundaryTransitionCount_compl]; exact S.2.2.1⟩
        | Sum.inr T =>
          let T' := T.1.map (finCongr (Nat.add_comm n m)).toEmbedding
          have hT'_card : T'.card = n := by rw [Finset.card_map]; exact T.2.1
          have hT'_cnt : boundaryTransitionCount (m + n) T' = i := by
            rw [boundaryTransitionCount_map_finCongr]; exact T.2.2.1
          ⟨(Finset.univ \ T', T'),
            by dsimp only; have hsub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T')
               rw [Finset.card_univ, Fintype.card_fin, hT'_card] at hsub; omega,
            hT'_card, Finset.sdiff_disjoint,
            by rw [boundaryTransitionCount_compl]; exact hT'_cnt, hT'_cnt⟩
      left_inv := fun p ↦ by
        rcases p with ⟨⟨S, T⟩, hS, hT, hdisj, hci1, hci2⟩
        by_cases h0 : ⟨0, hmn⟩ ∈ S
        · simp only [h0, ↓reduceDIte]; apply Subtype.ext
          exact Prod.ext rfl (sdiff_eq_of_disjoint_of_card hS hT hdisj).symm
        · simp only [h0, ↓reduceDIte]; apply Subtype.ext; dsimp only
          have hS_eq : S = Finset.univ \ T := by
            refine Finset.eq_of_subset_of_card_le
              (fun _ hx ↦ Finset.mem_sdiff.mpr
                ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj hx⟩) ?_
            have hsub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
            rw [Finset.card_univ, Fintype.card_fin, hT] at hsub; rw [hS]; omega
          rw [finset_map_finCongr_cancel]; exact Prod.ext hS_eq.symm rfl
      right_inv := fun s ↦ by
        rcases s with S | T
        · simp [S.2.2.2]
        · have h0_not : ⟨0, hmn⟩ ∉ Finset.univ \
              (T.1.map (finCongr (Nat.add_comm n m)).toEmbedding) := by
            rw [Finset.mem_sdiff, not_and, not_not]
            exact fun _ ↦ Finset.mem_map.mpr ⟨⟨0, hnm⟩, T.2.2.2, by ext; simp⟩
          simp only [h0_not, ↓reduceDIte]; congr 1; apply Subtype.ext
          exact finset_map_finCongr_cancel (Nat.add_comm n m) T.1 }
  rw [Fintype.card_congr hequiv, Fintype.card_sum,
      card_zeroMemSubset (by omega) (by omega) hi1 himin hmn,
      card_zeroMemSubset (by omega) (by omega) hi1 (by omega) hnm]

/-- **Theorem 7 (, `m = n`)**:
For `n ≥ 3` and `1 ≤ i ≤ n`, the number of unordered pairs of disjoint undirected monotonic
`n`-cycles in $K_{2n}$ each having `i` interior edges is $\binom{n}{n-i}\binom{n-1}{n-i}$. -/
theorem card_disjointMonotonicCyclePairEq {n i : ℕ}
    (hn : 3 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    Fintype.card (DisjointMonotonicCyclePairEq n i) =
      n.choose (n - i) * (n - 1).choose (n - i) := by
  classical
  let emb : Fin (n + n) ↪ Fin (2 * n) := (finCongr (two_mul n).symm).toEmbedding
  let emb' : Fin (2 * n) ↪ Fin (n + n) := (finCongr (two_mul n)).toEmbedding
  let π : DisjointMonotonicCyclePairNE n n i → DisjointMonotonicCyclePairEq n i := fun p ↦
    ⟨s(p.1.1.map emb, p.1.2.map emb), by
      intro a b hab; rw [Sym2.eq_iff] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by rw [Finset.card_map]; exact p.2.1, by rw [Finset.card_map]; exact p.2.2.1,
          (Finset.disjoint_map _).mpr p.2.2.2.1,
          by rw [boundaryTransitionCount_map_finCongr]; exact p.2.2.2.2.1,
          by rw [boundaryTransitionCount_map_finCongr]; exact p.2.2.2.2.2⟩
      · exact ⟨by rw [Finset.card_map]; exact p.2.2.1, by rw [Finset.card_map]; exact p.2.1,
          ((Finset.disjoint_map _).mpr p.2.2.2.1).symm,
          by rw [boundaryTransitionCount_map_finCongr]; exact p.2.2.2.2.2,
          by rw [boundaryTransitionCount_map_finCongr]; exact p.2.2.2.2.1⟩⟩
  have hfiber : ∀ e : DisjointMonotonicCyclePairEq n i,
      (Finset.univ.filter fun p ↦ π p = e).card = 2 := by
    intro e; induction e using Subtype.recOn with | _ e he =>
      induction e using Sym2.ind with | _ A B =>
        obtain ⟨hA, hB, hdisj, hcA, hcB⟩ := he A B rfl
        have hAB_ne : A ≠ B := by
          intro h; subst h; have hb : A ⊓ A = ⊥ := hdisj.eq_bot
          rw [inf_idem, Finset.bot_eq_empty] at hb; rw [hb, Finset.card_empty] at hA; omega
        let p₁ : DisjointMonotonicCyclePairNE n n i :=
          ⟨(A.map emb', B.map emb'), by rw [Finset.card_map]; exact hA,
            by rw [Finset.card_map]; exact hB, (Finset.disjoint_map _).mpr hdisj,
            by rw [boundaryTransitionCount_map_finCongr]; exact hcA,
            by rw [boundaryTransitionCount_map_finCongr]; exact hcB⟩
        let p₂ : DisjointMonotonicCyclePairNE n n i :=
          ⟨(B.map emb', A.map emb'), by rw [Finset.card_map]; exact hB,
            by rw [Finset.card_map]; exact hA, ((Finset.disjoint_map _).mpr hdisj).symm,
            by rw [boundaryTransitionCount_map_finCongr]; exact hcB,
            by rw [boundaryTransitionCount_map_finCongr]; exact hcA⟩
        have hp12_ne : p₁ ≠ p₂ := by
          intro h; have hf := congrArg (fun q : DisjointMonotonicCyclePairNE n n i ↦ q.1.1) h
          dsimp [p₁, p₂] at hf; apply hAB_ne; ext x
          rw [← Finset.mem_map' emb', hf, Finset.mem_map' emb']
        have hfilt_eq : (Finset.univ.filter fun p ↦ π p = ⟨s(A, B), he⟩) = {p₁, p₂} := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · have hv := congrArg Subtype.val h; dsimp only [π] at hv; rw [Sym2.eq_iff] at hv
            rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; apply Subtype.ext; dsimp [p₁]
              rw [← h1, ← h2, finset_map_finCongr_cancel, finset_map_finCongr_cancel]
            · right; apply Subtype.ext; dsimp [p₂]
              rw [← h1, ← h2, finset_map_finCongr_cancel, finset_map_finCongr_cancel]
          · rcases h with rfl | rfl <;> apply Subtype.ext <;>
              dsimp [π, p₁, p₂] <;> rw [Sym2.eq_iff]
            · left; exact ⟨finset_map_finCongr_cancel _ _, finset_map_finCongr_cancel _ _⟩
            · right; exact ⟨finset_map_finCongr_cancel _ _, finset_map_finCongr_cancel _ _⟩
        rw [hfilt_eq, Finset.card_pair hp12_ne]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := π)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  simp_rw [hfiber] at hsum
  rw [Finset.sum_const, Finset.card_univ, Finset.card_univ, smul_eq_mul, mul_comm,
      card_disjointMonotonicCyclePairNE hn hn hi1 (by omega)] at hsum; omega

/-- **Theorem 7 (, `m ≠ n`, unordered pairs)**:
For `m, n ≥ 3` with `m ≠ n` and `1 ≤ i ≤ min m n`, the number of unordered pairs of disjoint
undirected monotonic `m`- and `n`-cycles in $K_{m+n}$ each having `i` interior edges is
$\binom{m}{m-i}\binom{n-1}{n-i} + \binom{n}{n-i}\binom{m-1}{m-i}$. -/
theorem card_unorderedDisjointMonotonicCyclePair_ne {m n i : ℕ}
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hne : m ≠ n) (hi1 : 1 ≤ i) (himin : i ≤ min m n) :
    Fintype.card (UnorderedDisjointMonotonicCyclePair m n i) =
      m.choose (m - i) * (n - 1).choose (n - i) +
      n.choose (n - i) * (m - 1).choose (m - i) := by
  classical
  let f : DisjointMonotonicCyclePairNE m n i → UnorderedDisjointMonotonicCyclePair m n i :=
    fun p ↦ ⟨s(p.1.1, p.1.2), p.1.1, p.1.2, rfl,
      p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  have hf_bij : Function.Bijective f :=
    ⟨fun p₁ p₂ h ↦ by
      have hv := congrArg Subtype.val h; dsimp only [f] at hv; rw [Sym2.eq_iff] at hv
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Subtype.ext (Prod.ext h1 h2)
      · exact absurd (p₁.2.1.symm.trans (h1 ▸ p₂.2.2.1)) hne,
     fun ⟨_, A, B, rfl, hA, hB, hdisj, hcA, hcB⟩ ↦ ⟨⟨(A, B), hA, hB, hdisj, hcA, hcB⟩, rfl⟩⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f hf_bij)]
  exact card_disjointMonotonicCyclePairNE hm hn hi1 himin

/-- **Theorem 7 (, `m = n`, unordered pairs)**:
For `n ≥ 3` and `1 ≤ i ≤ n`, the number of unordered pairs of disjoint undirected monotonic
`n`-cycles in $K_{2n}$ each having `i` interior edges is $\binom{n}{n-i}\binom{n-1}{n-i}$. -/
theorem card_unorderedDisjointMonotonicCyclePair_eq {n i : ℕ}
    (hn : 3 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    Fintype.card (UnorderedDisjointMonotonicCyclePair n n i) =
      n.choose (n - i) * (n - 1).choose (n - i) := by
  classical
  have hspec : ∀ {N M : ℕ} (h : N = M) (A B : Finset (Fin N)),
      A.card = n → B.card = n → Disjoint A B →
      boundaryTransitionCount N A = i → boundaryTransitionCount N B = i →
      let f := (finCongr h).toEmbedding
      (A.map f).card = n ∧ (B.map f).card = n ∧ Disjoint (A.map f) (B.map f) ∧
        boundaryTransitionCount M (A.map f) = i ∧ boundaryTransitionCount M (B.map f) = i :=
    fun _ _ _ hA hB hdisj hcA hcB ↦ ⟨by simpa using hA, by simpa using hB,
      (Finset.disjoint_map _).mpr hdisj, by rwa [boundaryTransitionCount_map_finCongr],
      by rwa [boundaryTransitionCount_map_finCongr]⟩
  have hcancel : ∀ {N M : ℕ} (h : N = M) (e : Sym2 (Finset (Fin N))),
      (e.map (Finset.map (finCongr h).toEmbedding)).map
        (Finset.map (finCongr h.symm).toEmbedding) = e := fun h ↦ Sym2.ind fun A B ↦ by
    rw [Sym2.map_mk, Sym2.map_mk, finset_map_finCongr_cancel, finset_map_finCongr_cancel]
  let emb : Fin (2 * n) ↪ Fin (n + n) := (finCongr (two_mul n)).toEmbedding
  let emb' : Fin (n + n) ↪ Fin (2 * n) := (finCongr (two_mul n).symm).toEmbedding
  have hequiv : DisjointMonotonicCyclePairEq n i ≃ UnorderedDisjointMonotonicCyclePair n n i :=
    { toFun := fun ⟨e, he⟩ ↦ ⟨e.map (Finset.map emb),
        Sym2.ind (fun A B hAB ↦ by
          obtain ⟨hA, hB, hdisj, hcA, hcB⟩ := hAB A B rfl
          exact ⟨A.map emb, B.map emb, Sym2.map_mk _ A B,
            hspec (two_mul n) A B hA hB hdisj hcA hcB⟩) e he⟩
      invFun := fun ⟨e, he⟩ ↦ ⟨e.map (Finset.map emb'), fun a b hab ↦ by
        rcases he with ⟨A, B, rfl, hA, hB, hdisj, hcA, hcB⟩
        rw [Sym2.map_mk, Sym2.eq_iff] at hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hspec (two_mul n).symm A B hA hB hdisj hcA hcB
        · exact hspec (two_mul n).symm B A hB hA hdisj.symm hcB hcA⟩
      left_inv := fun ⟨e, _⟩ ↦ Subtype.ext (hcancel (two_mul n) e)
      right_inv := fun ⟨e, _⟩ ↦ Subtype.ext (hcancel (two_mul n).symm e) }
  rw [← Fintype.card_congr hequiv]
  exact card_disjointMonotonicCyclePairEq hn hi1 hin

/-- Vandermonde identity (`rev4.tex` lines 671–676): summing the counts of disjoint monotonic
`n`-cycle pairs in $K_{2n}$ over `1 ≤ i ≤ n` yields $\binom{2n - 1}{n - 1}$. -/
theorem sum_card_disjointMonotonicCyclePairEq {n : ℕ} (hn : 3 ≤ n) :
    (∑ i ∈ Finset.Icc 1 n, Fintype.card (DisjointMonotonicCyclePairEq n i)) =
      (2 * n - 1).choose (n - 1) := by
  calc (∑ i ∈ Finset.Icc 1 n, Fintype.card (DisjointMonotonicCyclePairEq n i))
      = ∑ i ∈ Finset.Icc 1 n, n.choose (n - i) * (n - 1).choose (n - i) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [Finset.mem_Icc] at hi; exact card_disjointMonotonicCyclePairEq hn hi.1 hi.2
    _ = ∑ j ∈ Finset.range n, n.choose j * (n - 1).choose (n - 1 - j) :=
        Finset.sum_bij (fun i _ ↦ n - i)
          (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
          (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
          (fun j hj ↦ ⟨n - j,
            Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩,
            by have := Finset.mem_range.mp hj; omega⟩)
          (fun i hi ↦ by
            rw [Finset.mem_Icc] at hi; rw [Nat.choose_symm (by omega : n - i ≤ n - 1)])
    _ = (n + (n - 1)).choose (n - 1) := by
        rw [Nat.add_choose_eq,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ n.choose a * (n - 1).choose b),
            show (n - 1).succ = n by omega]
    _ = (2 * n - 1).choose (n - 1) := by rw [show n + (n - 1) = 2 * n - 1 by omega]

/-! ### Table 3 sample verifications (`n = 3` and `n = 4`) -/

/-- Table 3 (`n = 3, i = 1`): there are `3` unordered pairs of disjoint monotonic `3`-cycles
in $K_6$ with `1` interior edge each. -/
theorem card_disjointMonotonicCyclePairEq_three_one :
    Fintype.card (DisjointMonotonicCyclePairEq 3 1) = 3 := by
  rw [card_disjointMonotonicCyclePairEq (by omega) (by omega) (by omega)]; decide

/-- Table 3 (`n = 3, i = 2`): there are `6` unordered pairs of disjoint monotonic `3`-cycles
in $K_6$ with `2` interior edges each. -/
theorem card_disjointMonotonicCyclePairEq_three_two :
    Fintype.card (DisjointMonotonicCyclePairEq 3 2) = 6 := by
  rw [card_disjointMonotonicCyclePairEq (by omega) (by omega) (by omega)]; decide

/-- Table 3 (`n = 3, i = 3`): there is `1` unordered pair of disjoint monotonic `3`-cycles
in $K_6$ with `3` interior edges each. -/
theorem card_disjointMonotonicCyclePairEq_three_three :
    Fintype.card (DisjointMonotonicCyclePairEq 3 3) = 1 := by
  rw [card_disjointMonotonicCyclePairEq (by omega) (by omega) (by omega)]; decide

/-- Table 3 (`n = 4, i = 1`): there are `4` unordered pairs of disjoint monotonic `4`-cycles
in $K_8$ with `1` interior edge each. -/
theorem card_disjointMonotonicCyclePairEq_four_one :
    Fintype.card (DisjointMonotonicCyclePairEq 4 1) = 4 := by
  rw [card_disjointMonotonicCyclePairEq (by omega) (by omega) (by omega)]; decide

/-- Table 3 (`n = 4, i = 2`): there are `18` unordered pairs of disjoint monotonic `4`-cycles
in $K_8$ with `2` interior edges each. -/
theorem card_disjointMonotonicCyclePairEq_four_two :
    Fintype.card (DisjointMonotonicCyclePairEq 4 2) = 18 := by
  rw [card_disjointMonotonicCyclePairEq (by omega) (by omega) (by omega)]; decide

/-- Table 3 (`n = 4, i = 3`): there are `12` unordered pairs of disjoint monotonic `4`-cycles
in $K_8$ with `3` interior edges each. -/
theorem card_disjointMonotonicCyclePairEq_four_three :
    Fintype.card (DisjointMonotonicCyclePairEq 4 3) = 12 := by
  rw [card_disjointMonotonicCyclePairEq (by omega) (by omega) (by omega)]; decide

/-- Table 3 (`n = 4, i = 4`): there is `1` unordered pair of disjoint monotonic `4`-cycles
in $K_8$ with `4` interior edges each. -/
theorem card_disjointMonotonicCyclePairEq_four_four :
    Fintype.card (DisjointMonotonicCyclePairEq 4 4) = 1 := by
  rw [card_disjointMonotonicCyclePairEq (by omega) (by omega) (by omega)]; decide

end Theorem7

end Papers.arxiv_2301_02082
