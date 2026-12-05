module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Munemasa, Yuuho Tanaka, "Convex
   subgraphs and spanning trees of the square cycles", arXiv:2302.09283 (v1),
   https://arxiv.org/abs/2302.09283. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09283.StripGraph
public import Papers.arxiv_2302_09283.StripTailsProperties

/-!
# Core-and-Tails Decomposition of Strip Graphs with Tails

This module decomposes the strip graph with tails $S_{n, k, j_0}$ (shifted so that $j_0 = m - 1$
with $m = n - 2k$) into the core strip graph $S_m$ on $\{1, \dots, m\}$ together with $k$
successively attached degree-$1$ even and odd tail tips, from Section 2 of Akihiro Munemasa and
Yuuho Tanaka, *Convex subgraphs and spanning trees of the square cycles* (`arXiv:2302.09283v1`).

## Main declarations

- `Papers.arxiv_2302_09283.tailVerts`, `Papers.arxiv_2302_09283.tailVerts_zero`,
  `Papers.arxiv_2302_09283.tailVerts_succ`, `Papers.arxiv_2302_09283.tailVerts_full`: the
  cumulative vertex subsets adding one even tip and one odd tip per step from $\{1, \dots, m\}$
  to $\{1, \dots, n\}$.
- `Papers.arxiv_2302_09283.evenTip_unique_adj`, `Papers.arxiv_2302_09283.oddTip_unique_adj`:
  unique-neighbor (degree-$1$ leaf) characterizations of the newly attached vertices at each tail
  step.
- `Papers.arxiv_2302_09283.induceIccIsoStripGraphWithTails`,
  `Papers.arxiv_2302_09283.induceCoreIsoStripGraph`: graph isomorphisms identifying the full
  vertex range $\{1, \dots, n\}$ with $S_{n, k, j_0}$ and the core $\{1, \dots, m\}$ with $S_m$.

## Source correspondence

- `arXiv:2302.09283v1`, Section 2 (`\label{sec:2}`, lines 245–250): structural decomposition of
  $S_{n,k,j}$ as $S_{n-2k}$ with two tails of length $k$ attached.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_09283

open SimpleGraph

private lemma zmod_natCast_sub_eq_iff {n a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ n)
    {c : ℕ} (hc₂ : c < n) :
    (b : ZMod n) - (a : ZMod n) = (c : ZMod n) ↔ b - a = c := by
  have hne0 : NeZero n := ⟨by omega⟩
  have hd_lt : b - a < n := by omega
  have hcast : ((b - a : ℕ) : ZMod n) = (b : ZMod n) - (a : ZMod n) := Nat.cast_sub hab.le
  rw [← hcast]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hval := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt hd_lt, ZMod.val_natCast_of_lt hc₂] at hval

private lemma zmod_natCast_ne_zero_of_Icc {n x : ℕ} (hx₁ : 1 ≤ x) (hx₂ : x < n) :
    (x : ZMod n) ≠ 0 := by
  have hne0 : NeZero n := ⟨by omega⟩
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hx₂, ZMod.val_zero] at hval
  omega

private lemma zmod_intCast_eq_iff_of_Icc_nat {n : ℕ} {i j : ℤ} (hi₁ : 0 ≤ i) (hi₂ : i < n)
    (hj₁ : 0 ≤ j) (hj₂ : j < n) :
    (i : ZMod n) = (j : ZMod n) ↔ i = j := by
  have hne0 : NeZero n := ⟨by omega⟩
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  lift i to ℕ using hi₁
  lift j to ℕ using hj₁
  norm_cast at hi₂ hj₂ h ⊢
  have hval := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt hi₂, ZMod.val_natCast_of_lt hj₂] at hval

private lemma comap_stripGraphWithTails_adj_of_lt {n m : ℕ} {k : ℤ} (hn : 5 ≤ n) (hm₁ : 1 ≤ m)
    (hk₀ : 0 ≤ k) (hmn : (m : ℤ) + 2 * k = n) {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hb : b ≤ n) :
    ((stripGraphWithTails n k ((m : ℤ) - 1)).comap (fun x : ℕ ↦ (x : ZMod n))).Adj a b ↔
      (b = a + 1 ∧ b ≤ m) ∨ (b = a + 2 ∧ a ≠ m - 1) ∨ (a = 1 ∧ b = n - 1 ∧ m < n) := by
  let j₀ : ℤ := (m : ℤ) - 1
  have hj₀_end : j₀ + 2 * k + 1 = (n : ℤ) := by omega
  have hm_le : m ≤ n := by omega
  rw [comap_adj, ← mem_edgeSet, edgeSet_stripGraphWithTails, Set.mem_sdiff, Finset.mem_coe,
    mem_edgeSet, escapeRoute_def, hj₀_end]
  refine ⟨fun ⟨hadj_sq, hnot_esc⟩ ↦ ?_, fun hcases ↦ ?_⟩
  · rw [squareCycleGraph_adj] at hadj_sq
    rcases hadj_sq.2 with h1 | h2 | h3 | h4
    · have hba : (b : ZMod n) - (a : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), ZMod.natCast_self, zero_sub, Nat.cast_one]
        linear_combination -h1
      have hd : b - a = n - 1 := (zmod_natCast_sub_eq_iff ha hab hb (by omega)).mp hba
      have ha1 : a = 1 := by omega
      have hbn : b = n := by omega
      exfalso; apply hnot_esc
      rw [ha1, hbn, Finset.mem_union]; right; rw [Finset.mem_image]
      refine ⟨n, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
      rw [frameEdge_def, Sym2.eq_swap]; push_cast; rw [ZMod.natCast_self, zero_add]
    · have hba : (b : ZMod n) - (a : ZMod n) = ((n - 2 : ℕ) : ZMod n) := by
        rw [Nat.cast_sub (by omega : 2 ≤ n), ZMod.natCast_self, zero_sub, Nat.cast_ofNat]
        linear_combination -h2
      have hd : b - a = n - 2 := (zmod_natCast_sub_eq_iff ha hab hb (by omega)).mp hba
      rcases (by omega : (a = 1 ∧ b = n - 1) ∨ (a = 2 ∧ b = n)) with ⟨ha1, hbn⟩ | ⟨ha2, hbn⟩
      · refine Or.inr (Or.inr ⟨ha1, hbn, ?_⟩)
        by_contra hnot_lt
        have hmn_eq : m = n := by omega
        apply hnot_esc
        rw [ha1, hbn, Finset.mem_union]; left; rw [Finset.mem_insert]; left
        rw [hmn_eq, windowEdge_def, Sym2.eq_swap, Nat.cast_sub (by omega : 1 ≤ n)]
        push_cast; rw [ZMod.natCast_self]; congr 1; ring
      · exfalso; apply hnot_esc
        rw [ha2, hbn, Finset.mem_union]; left; rw [Finset.mem_insert]; right
        rw [Finset.mem_singleton, windowEdge_def, Sym2.eq_swap]
        push_cast; rw [ZMod.natCast_self, zero_add]
    · have hd : b - a = 1 :=
        (zmod_natCast_sub_eq_iff ha hab hb (by omega)).mp (by simpa using h3)
      have hba : b = a + 1 := by omega
      subst hba
      refine Or.inl ⟨rfl, ?_⟩
      by_contra hgt
      apply hnot_esc
      rw [Finset.mem_union]; right; rw [Finset.mem_image]
      refine ⟨a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [frameEdge_def]; push_cast; rfl
    · have hd : b - a = 2 :=
        (zmod_natCast_sub_eq_iff ha hab hb (by omega)).mp (by simpa using h4)
      have hba : b = a + 2 := by omega
      subst hba
      refine Or.inr (Or.inl ⟨rfl, fun ha_eq ↦ hnot_esc ?_⟩)
      rw [Finset.mem_union]; left; rw [Finset.mem_insert]; left
      have haj : (a : ℤ) = (m : ℤ) - 1 := by omega
      rw [← haj, windowEdge_def]; push_cast; rfl
  · rcases hcases with ⟨rfl, hbm⟩ | ⟨rfl, hane⟩ | ⟨rfl, rfl, hmlt⟩
    · have hedge : s((a : ZMod n), ((a + 1 : ℕ) : ZMod n)) = frameEdge n a := by
        rw [frameEdge_def]; push_cast; rfl
      rw [← mem_edgeSet, hedge]
      refine ⟨frameEdge_mem_edgeSet hn a, fun hesc ↦ ?_⟩
      rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hesc
      rcases hesc with (hw | hw) | ⟨r, hr, hfr⟩
      · exact frameEdge_ne_windowEdge hn a j₀ hw
      · exact frameEdge_ne_windowEdge hn a n hw
      · rw [Finset.mem_Icc] at hr
        have hza := (frameEdge_eq_frameEdge_iff hn).mp hfr
        rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
        · rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self] at hza
          exact zmod_natCast_ne_zero_of_Icc ha (by omega) hza.symm
        · have h_eq := (zmod_intCast_eq_iff_of_Icc_nat (by omega) (by omega)
            (by omega) (by omega)).mp hza
          omega
    · have hedge : s((a : ZMod n), ((a + 2 : ℕ) : ZMod n)) = windowEdge n a := by
        rw [windowEdge_def]; push_cast; rfl
      rw [← mem_edgeSet, hedge]
      refine ⟨windowEdge_mem_edgeSet hn a, fun hesc ↦ ?_⟩
      rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hesc
      rcases hesc with (hw | hw) | ⟨r, _, hfr⟩
      · have hza := (windowEdge_eq_windowEdge_iff hn).mp hw
        have h_eq := (zmod_intCast_eq_iff_of_Icc_nat (by omega) (by omega)
          (by omega) (by omega)).mp hza
        exact hane (by omega)
      · have hza := (windowEdge_eq_windowEdge_iff hn).mp hw
        rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self] at hza
        exact zmod_natCast_ne_zero_of_Icc ha (by omega) hza
      · exact frameEdge_ne_windowEdge hn r a hfr
    · have hedge : s(((1 : ℕ) : ZMod n), ((n - 1 : ℕ) : ZMod n)) =
          windowEdge n ((n : ℤ) - 1) := by
        rw [windowEdge_def, Sym2.eq_swap, Nat.cast_sub (by omega : 1 ≤ n)]
        push_cast; rw [ZMod.natCast_self]; ring_nf
      rw [← mem_edgeSet, hedge]
      refine ⟨windowEdge_mem_edgeSet hn ((n : ℤ) - 1), fun hesc ↦ ?_⟩
      rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hesc
      rcases hesc with (hw | hw) | ⟨r, _, hfr⟩
      · have hza := (windowEdge_eq_windowEdge_iff hn).mp hw
        have h_eq := (zmod_intCast_eq_iff_of_Icc_nat (by omega) (by omega)
          (by omega) (by omega)).mp hza
        omega
      · have hza := (windowEdge_eq_windowEdge_iff hn).mp hw
        have h0n : ((0 : ℤ) : ZMod n) = ((n : ℤ) : ZMod n) := by simp
        rw [← h0n] at hza
        have h_eq := (zmod_intCast_eq_iff_of_Icc_nat (by omega) (by omega)
          (by omega) (by omega)).mp hza
        omega
      · exact frameEdge_ne_windowEdge hn r ((n : ℤ) - 1) hfr

/-- Cumulative vertex set consisting of the core `{1, …, m}` together with the first `r`
pairs of even and odd tail vertices. -/
def tailVerts (m n r : ℕ) : Finset ℕ :=
  Finset.Icc 1 m ∪ (Finset.range r).image (fun s ↦ m + 2 * (s + 1)) ∪
    (Finset.range r).image (fun s ↦ n - (2 * s + 1))

private lemma mem_tailVerts_iff {m n r x : ℕ} :
    x ∈ tailVerts m n r ↔
      (1 ≤ x ∧ x ≤ m) ∨ (∃ s < r, x = m + 2 * (s + 1)) ∨ (∃ s < r, x = n - (2 * s + 1)) := by
  simp only [tailVerts, Finset.mem_union, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ((hcore | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
    · exact Or.inl hcore
    · exact Or.inr (Or.inl ⟨s, hs, rfl⟩)
    · exact Or.inr (Or.inr ⟨s, hs, rfl⟩)
  · rintro (hcore | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact Or.inl (Or.inl hcore)
    · exact Or.inl (Or.inr ⟨s, hs, rfl⟩)
    · exact Or.inr ⟨s, hs, rfl⟩

/-- At step `0`, `tailVerts m n 0` equals the core interval `Finset.Icc 1 m`. -/
@[simp]
theorem tailVerts_zero (m n : ℕ) : tailVerts m n 0 = Finset.Icc 1 m := by
  simp [tailVerts]

/-- Every vertex set `tailVerts m n r` with `r ≤ k₀` lies inside `Finset.Icc 1 n`. -/
theorem tailVerts_subset_Icc {m n k₀ r : ℕ} (hm₁ : 1 ≤ m) (hmn : m + 2 * k₀ = n)
    (hr : r ≤ k₀) : tailVerts m n r ⊆ Finset.Icc 1 n := by
  intro x hx
  rw [Finset.mem_Icc]
  rcases mem_tailVerts_iff.mp hx with ⟨h1, h2⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ <;> omega

/-- After `k₀` steps with `m + 2 * k₀ = n`, `tailVerts m n k₀` covers `Finset.Icc 1 n`. -/
theorem tailVerts_full {m n k₀ : ℕ} (hm₁ : 1 ≤ m) (hmn : m + 2 * k₀ = n) :
    tailVerts m n k₀ = Finset.Icc 1 n := by
  refine Finset.Subset.antisymm (tailVerts_subset_Icc hm₁ hmn le_rfl) fun x hx ↦ ?_
  rw [Finset.mem_Icc] at hx
  rw [mem_tailVerts_iff]
  rcases le_or_gt x m with hle | hgt
  · exact Or.inl ⟨hx.1, hle⟩
  · rcases Nat.even_or_odd (x - (m + 1)) with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact Or.inr (Or.inr ⟨k₀ - 1 - s, by omega, by omega⟩)
    · exact Or.inr (Or.inl ⟨s, by omega, by omega⟩)

/-- Step expansion inserting the `r`-th even and odd tail tips into `tailVerts m n r`. -/
theorem tailVerts_succ (m n r : ℕ) :
    tailVerts m n (r + 1) =
      insert (n - (2 * r + 1)) (insert (m + 2 * (r + 1)) (tailVerts m n r)) := by
  ext x
  simp only [mem_tailVerts_iff, Finset.mem_insert]
  refine ⟨?_, ?_⟩
  · rintro (hcore | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl hcore))
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hs) with rfl | hslt
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, hslt, rfl⟩)))
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hs) with rfl | hslt
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨s, hslt, rfl⟩)))
  · rintro (rfl | rfl | hcore | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact Or.inr (Or.inr ⟨r, Nat.lt_succ_self r, rfl⟩)
    · exact Or.inr (Or.inl ⟨r, Nat.lt_succ_self r, rfl⟩)
    · exact Or.inl hcore
    · exact Or.inr (Or.inl ⟨s, Nat.lt_succ_of_lt hs, rfl⟩)
    · exact Or.inr (Or.inr ⟨s, Nat.lt_succ_of_lt hs, rfl⟩)

/-- The `(r + 1)`-st even tail tip `m + 2 * (r + 1)` is fresh in `tailVerts m n r`. -/
theorem evenTip_notMem_tailVerts {m n k₀ r : ℕ} (hmn : m + 2 * k₀ = n) (hr : r < k₀) :
    m + 2 * (r + 1) ∉ tailVerts m n r := by
  rw [mem_tailVerts_iff]
  rintro (⟨_, h2⟩ | ⟨s, hs, heq⟩ | ⟨s, hs, heq⟩) <;> omega

/-- The parent `m + 2 * r` of the next even tip already lies in `tailVerts m n r`. -/
theorem evenParent_mem_tailVerts {m n r : ℕ} (hm₁ : 1 ≤ m) :
    m + 2 * r ∈ tailVerts m n r := by
  rw [mem_tailVerts_iff]
  rcases r with _ | r'
  · exact Or.inl ⟨hm₁, le_rfl⟩
  · exact Or.inr (Or.inl ⟨r', Nat.lt_succ_self r', rfl⟩)

/-- The `r`-th odd tail tip `n - (2 * r + 1)` is fresh after inserting the even tip. -/
theorem oddTip_notMem_insert_evenTip {m n k₀ r : ℕ} (hmn : m + 2 * k₀ = n) (hr : r < k₀) :
    n - (2 * r + 1) ∉ insert (m + 2 * (r + 1)) (tailVerts m n r) := by
  rw [Finset.mem_insert, mem_tailVerts_iff]
  rintro (heq | ⟨_, h2⟩ | ⟨s, hs, heq⟩ | ⟨s, hs, heq⟩) <;> omega

/-- The parent of the `r`-th odd tip lies in `insert (m + 2 * (r + 1)) (tailVerts m n r)`. -/
theorem oddParent_mem_insert_evenTip {m n r : ℕ} (hm₁ : 1 ≤ m) :
    (if r = 0 then 1 else n - (2 * r - 1)) ∈ insert (m + 2 * (r + 1)) (tailVerts m n r) := by
  rw [Finset.mem_insert, mem_tailVerts_iff]
  rcases r with _ | r'
  · simp [hm₁]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    refine Or.inr (Or.inr (Or.inr ⟨r', Nat.lt_succ_self r', ?_⟩))
    omega

/-- In `stripGraphWithTails n k (m - 1)` lifted to `ℕ`, the new even tail tip `m + 2 * (r + 1)`
has unique neighbor `m + 2 * r` inside `insert (m + 2 * (r + 1)) (tailVerts m n r)`. -/
theorem evenTip_unique_adj {n m k₀ r : ℕ} {k : ℤ} (hn : 5 ≤ n) (hm₁ : 1 ≤ m)
    (hk₀ : 0 ≤ k) (hmn_z : (m : ℤ) + 2 * k = n) (hmn : m + 2 * k₀ = n) (hr : r < k₀) :
    ∀ w ∈ insert (m + 2 * (r + 1)) (tailVerts m n r),
      ((stripGraphWithTails n k ((m : ℤ) - 1)).comap (fun x : ℕ ↦ (x : ZMod n))).Adj
        w (m + 2 * (r + 1)) ↔ w = m + 2 * r := by
  let H := (stripGraphWithTails n k ((m : ℤ) - 1)).comap (fun x : ℕ ↦ (x : ZMod n))
  let x := m + 2 * (r + 1)
  intro w hw
  have hsub : insert x (tailVerts m n r) ⊆ Finset.Icc 1 n := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · exact tailVerts_subset_Icc hm₁ hmn hr.le hz'
  obtain ⟨hw1, hwn⟩ := Finset.mem_Icc.mp (hsub hw)
  refine ⟨fun hadj ↦ ?_, fun hweq ↦ ?_⟩
  · rcases lt_trichotomy w x with hlt | rfl | hgt
    · rcases (comap_stripGraphWithTails_adj_of_lt hn hm₁ hk₀ hmn_z hw1 hlt (by omega)).mp hadj with
        ⟨_, hxm⟩ | ⟨h2, _⟩ | ⟨_, hxn, _⟩ <;> omega
    · exact False.elim (H.loopless.irrefl _ hadj)
    · rcases (comap_stripGraphWithTails_adj_of_lt hn hm₁ hk₀ hmn_z (by omega) hgt hwn).mp
        hadj.symm with ⟨_, hwm⟩ | ⟨hw2, _⟩ | ⟨hx1, _, _⟩
      · omega
      · exfalso
        rcases Finset.mem_insert.mp hw with rfl | hw_tail
        · omega
        · rcases mem_tailVerts_iff.mp hw_tail with ⟨_, h2⟩ | ⟨s, hs, heq⟩ | ⟨s, hs, heq⟩ <;> omega
      · omega
  · subst hweq
    exact (comap_stripGraphWithTails_adj_of_lt hn hm₁ hk₀ hmn_z (by omega) (by omega)
      (by omega)).mpr (Or.inr (Or.inl ⟨by omega, by omega⟩))

/-- In `stripGraphWithTails n k (m - 1)` lifted to `ℕ`, the new odd tail tip `n - (2 * r + 1)` has
unique neighbor `if r = 0 then 1 else n - (2 * r - 1)` inside `tailVerts m n (r + 1)`. -/
theorem oddTip_unique_adj {n m k₀ r : ℕ} {k : ℤ} (hn : 5 ≤ n) (hm₁ : 1 ≤ m)
    (hk₀ : 0 ≤ k) (hmn_z : (m : ℤ) + 2 * k = n) (hmn : m + 2 * k₀ = n) (hr : r < k₀) :
    ∀ w ∈ tailVerts m n (r + 1),
      ((stripGraphWithTails n k ((m : ℤ) - 1)).comap (fun x : ℕ ↦ (x : ZMod n))).Adj
        w (n - (2 * r + 1)) ↔ w = (if r = 0 then 1 else n - (2 * r - 1)) := by
  let H := (stripGraphWithTails n k ((m : ℤ) - 1)).comap (fun x : ℕ ↦ (x : ZMod n))
  let y := n - (2 * r + 1)
  intro w hw
  obtain ⟨hw1, hwn⟩ := Finset.mem_Icc.mp (tailVerts_subset_Icc hm₁ hmn hr hw)
  refine ⟨fun hadj ↦ ?_, fun hweq ↦ ?_⟩
  · rcases lt_trichotomy w y with hlt | rfl | hgt
    · rcases (comap_stripGraphWithTails_adj_of_lt hn hm₁ hk₀ hmn_z hw1 hlt (by omega)).mp hadj with
        ⟨_, hym⟩ | ⟨hy2, hw_ne⟩ | ⟨hw_one, hyn, _⟩
      · omega
      · exfalso
        rcases mem_tailVerts_iff.mp hw with ⟨_, h2⟩ | ⟨s, hs, heq⟩ | ⟨s, hs, heq⟩ <;> omega
      · have hr0 : r = 0 := by omega
        simp [hr0, hw_one]
    · exact False.elim (H.loopless.irrefl _ hadj)
    · rcases (comap_stripGraphWithTails_adj_of_lt hn hm₁ hk₀ hmn_z (by omega) hgt hwn).mp
        hadj.symm with ⟨_, hwm⟩ | ⟨hw2, _⟩ | ⟨hy1, _, _⟩
      · omega
      · rcases eq_or_ne r 0 with rfl | hr0
        · omega
        · simp only [hr0, ↓reduceIte]; omega
      · omega
  · subst hweq
    rcases eq_or_ne r 0 with rfl | hr0
    · simp only [↓reduceIte]
      exact (comap_stripGraphWithTails_adj_of_lt hn hm₁ hk₀ hmn_z le_rfl (by omega)
        (by omega)).mpr (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩))
    · simp only [hr0, ↓reduceIte]
      exact ((comap_stripGraphWithTails_adj_of_lt hn hm₁ hk₀ hmn_z (by omega) (by omega)
        (by omega)).mpr (Or.inr (Or.inl ⟨by omega, by omega⟩))).symm

private def iccNatZModEquiv (n : ℕ) (hn : 5 ≤ n) : (Finset.Icc 1 n : Set ℕ) ≃ ZMod n :=
  have hne0 : NeZero n := ⟨by omega⟩
  { toFun := fun x ↦ (x.1 : ZMod n)
    invFun := fun z ↦
      if hz : z.val = 0 then
        ⟨n, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)⟩
      else
        ⟨z.val, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, (ZMod.val_lt z).le⟩)⟩
    left_inv := fun x ↦ by
      obtain ⟨hx1, hxn⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp x.2)
      dsimp only
      split_ifs with hz
      · rcases eq_or_lt_of_le hxn with hxeq | hxlt
        · exact Subtype.ext (by dsimp only; omega)
        · have hval : ((x.1 : ℕ) : ZMod n).val = x.1 := ZMod.val_natCast_of_lt hxlt
          omega
      · rcases eq_or_lt_of_le hxn with hxeq | hxlt
        · exfalso; apply hz; rw [hxeq, ZMod.natCast_self, ZMod.val_zero]
        · exact Subtype.ext (ZMod.val_natCast_of_lt hxlt)
    right_inv := fun z ↦ by
      dsimp only
      split_ifs with hz
      · rw [(ZMod.val_eq_zero z).mp hz]
        exact ZMod.natCast_self n
      · exact ZMod.natCast_zmod_val z }

/-- Graph isomorphism between the pullback of `stripGraphWithTails n k j₀` on `Finset.Icc 1 n`
and `stripGraphWithTails n k j₀` on `ZMod n`. -/
def induceIccIsoStripGraphWithTails {n : ℕ} (hn : 5 ≤ n) (k j₀ : ℤ) :
    ((stripGraphWithTails n k j₀).comap (fun x : ℕ ↦ (x : ZMod n))).induce
      (Finset.Icc 1 n : Set ℕ) ≃g stripGraphWithTails n k j₀ where
  toEquiv := iccNatZModEquiv n hn
  map_rel_iff' := Iff.rfl

/-- Graph isomorphism identifying the core `{1, …, m}` inside `stripGraphWithTails n k (m - 1)`
with `stripGraph m`. -/
def induceCoreIsoStripGraph {n m : ℕ} {k : ℤ} (hn : 5 ≤ n) (hm₁ : 1 ≤ m)
    (hk₀ : 0 ≤ k) (hmn_z : (m : ℤ) + 2 * k = n) :
    ((stripGraphWithTails n k ((m : ℤ) - 1)).comap (fun x : ℕ ↦ (x : ZMod n))).induce
      (Finset.Icc 1 m : Set ℕ) ≃g stripGraph m where
  toEquiv := Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe
  map_rel_iff' {u v} := by
    obtain ⟨hu1, hum⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp u.2)
    obtain ⟨hv1, hvm⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp v.2)
    have hm_le : m ≤ n := by omega
    refine Iff.symm ?_
    change ((stripGraphWithTails n k ((m : ℤ) - 1)).comap (fun x : ℕ ↦ (x : ZMod n))).Adj u.1 v.1 ↔
      (stripGraph m).Adj ⟨u.1, Finset.mem_coe.mp u.2⟩ ⟨v.1, Finset.mem_coe.mp v.2⟩
    rw [stripGraph_adj, le_abs, abs_le]
    dsimp only
    rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
    · rw [comap_stripGraphWithTails_adj_of_lt hn hm₁ hk₀ hmn_z hu1 hlt (by omega)]
      refine ⟨?_, fun h ↦ ?_⟩
      · rintro (⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, hvn, hmlt⟩)
        · omega
        · omega
        · exfalso; have : 2 * k ≥ 2 := by omega
          omega
      · rcases (by omega : v.1 = u.1 + 1 ∨ v.1 = u.1 + 2) with h1 | h2
        · exact Or.inl ⟨h1, hvm⟩
        · exact Or.inr (Or.inl ⟨h2, by omega⟩)
    · exact ⟨fun h ↦ False.elim (h.ne heq), fun _ ↦ by omega⟩
    · rw [adj_comm, comap_stripGraphWithTails_adj_of_lt hn hm₁ hk₀ hmn_z hv1 hgt (by omega)]
      refine ⟨?_, fun h ↦ ?_⟩
      · rintro (⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, hun, hmlt⟩)
        · omega
        · omega
        · exfalso; have : 2 * k ≥ 2 := by omega
          omega
      · rcases (by omega : u.1 = v.1 + 1 ∨ u.1 = v.1 + 2) with h1 | h2
        · exact Or.inl ⟨h1, hum⟩
        · exact Or.inr (Or.inl ⟨h2, by omega⟩)

end Papers.arxiv_2302_09283

end
