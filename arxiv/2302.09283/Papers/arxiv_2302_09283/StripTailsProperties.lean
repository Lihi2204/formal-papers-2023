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

public import Papers.arxiv_2302_09283.EscapeRoutes

/-!
# Connectivity and Triangle Convexity of Strip Graphs with Tails

This module establishes the connectedness and triangle convexity of strip graphs with tails
$S_{n, k, j}$ (`connected_stripGraphWithTails`, `isTriangleConvex_stripGraphWithTails`), together
with connectedness of `squareCycleGraph n` and the odd-order connectedness criterion for
`windowCycleGraph n` from Section 2 of Akihiro Munemasa and Yuuho Tanaka, *Convex subgraphs and
spanning trees of the square cycles* (`arXiv:2302.09283v1`).

## Main declarations

- `Papers.arxiv_2302_09283.connected_stripGraphWithTails`: for $n \ge 5$ and
  $0 \le k \le \lceil (n - 2) / 2 \rceil$, `stripGraphWithTails n k j` is connected.
- `Papers.arxiv_2302_09283.isTriangleConvex_stripGraphWithTails`: for $n \ge 5$ and
  $0 \le k \le \lceil (n - 2) / 2 \rceil$, `stripGraphWithTails n k j` is triangle-convex.
- `Papers.arxiv_2302_09283.connected_squareCycleGraph`: for $n \ge 5$, `squareCycleGraph n` is
  connected.
- `Papers.arxiv_2302_09283.connected_windowCycleGraph_iff_odd`: for $n \ge 5$,
  `windowCycleGraph n` is connected iff $n$ is odd.

## Source correspondence

- `arXiv:2302.09283v1`, Section 2 (`\label{sec:2}`, Preliminaries, lines 240–242):
  - `S_{n,k,j}` are connected spanning convex subgraphs: `connected_stripGraphWithTails`,
    `isTriangleConvex_stripGraphWithTails`.
  - Trivial connected spanning subgraphs $C_n^2$ and $(\mathbb{Z}_n, \mathcal{W}(n))$:
    `connected_squareCycleGraph`, `connected_windowCycleGraph_iff_odd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_09283

open SimpleGraph

/-! ### Private arithmetic and escape-route membership helpers -/

private lemma intCast_zmod_eq_iff_of_Icc {n : ℕ} {a i j : ℤ}
    (hi : i ∈ Finset.Icc a (a + (n : ℤ) - 1)) (hj : j ∈ Finset.Icc a (a + (n : ℤ) - 1)) :
    (i : ZMod n) = (j : ZMod n) ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  rw [Finset.mem_Icc] at hi hj
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨q, hq⟩ := h
  have hn_pos : (0 : ℤ) < n := by omega
  have hlt₁ : -(n : ℤ) < j - i := by omega
  have hlt₂ : j - i < (n : ℤ) := by omega
  rcases lt_trichotomy q 0 with hqneg | rfl | hqpos
  · nlinarith
  · omega
  · nlinarith

private lemma ncard_le_one_of_subset_singleton {α : Type*} {s : Set α} {x : α} (h : s ⊆ {x}) :
    s.ncard ≤ 1 :=
  (Set.ncard_le_ncard h (Set.finite_singleton x)).trans_eq (Set.ncard_singleton x)

private lemma windowEdge_mem_escapeRoute_zero_iff {n : ℕ} (hn : 5 ≤ n) (k i : ℤ) :
    windowEdge n i ∈ escapeRoute n k 0 ↔
      (i : ZMod n) = 0 ∨ (i : ZMod n) = ((2 * k + 1 : ℤ) : ZMod n) := by
  simp only [escapeRoute_def, zero_add, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image]
  have hnotframe : ¬∃ m ∈ Finset.Icc (1 : ℤ) (2 * k + 1), frameEdge n m = windowEdge n i :=
    fun ⟨m, _, hm⟩ ↦ frameEdge_ne_windowEdge hn m i hm
  rw [or_iff_left hnotframe, windowEdge_eq_windowEdge_iff hn, windowEdge_eq_windowEdge_iff hn,
    Int.cast_zero]

private lemma frameEdge_mem_escapeRoute_zero_iff {n : ℕ} (hn : 5 ≤ n) (k i : ℤ) :
    frameEdge n i ∈ escapeRoute n k 0 ↔
      ∃ m ∈ Finset.Icc (1 : ℤ) (2 * k + 1), (i : ZMod n) = (m : ZMod n) := by
  simp only [escapeRoute_def, zero_add, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image]
  have hnotwin : ¬(frameEdge n i = windowEdge n 0 ∨
      frameEdge n i = windowEdge n (2 * k + 1)) := by
    rintro (h | h)
    · exact frameEdge_ne_windowEdge hn i 0 h
    · exact frameEdge_ne_windowEdge hn i (2 * k + 1) h
  rw [or_iff_right hnotwin]
  refine exists_congr fun m ↦ and_congr_right fun _ ↦ ?_
  rw [eq_comm, frameEdge_eq_frameEdge_iff hn]

private lemma frameEdge_mem_escapeRoute_zero_iff_of_Icc {n : ℕ} (hn : 5 ≤ n) {k i : ℤ}
    (hk₁ : 2 * k + 1 ≤ n) (hi : i ∈ Finset.Icc (1 : ℤ) n) :
    frameEdge n i ∈ escapeRoute n k 0 ↔ i ≤ 2 * k + 1 := by
  rw [frameEdge_mem_escapeRoute_zero_iff hn]
  rw [Finset.mem_Icc] at hi
  refine ⟨fun ⟨m, hm, heq⟩ ↦ ?_, fun hle ↦ ⟨i, Finset.mem_Icc.mpr ⟨hi.1, hle⟩, rfl⟩⟩
  rw [Finset.mem_Icc] at hm
  have hi' : i ∈ Finset.Icc (1 : ℤ) (1 + (n : ℤ) - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hm' : m ∈ Finset.Icc (1 : ℤ) (1 + (n : ℤ) - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have him : i = m := (intCast_zmod_eq_iff_of_Icc hi' hm').mp heq
  omega

private lemma windowEdge_mem_escapeRoute_zero_iff_of_lt {n : ℕ} (hn : 5 ≤ n) {k i : ℤ}
    (hk₀ : 0 ≤ k) (hk₁ : 2 * k + 1 < n) (hi : i ∈ Finset.Icc (0 : ℤ) ((n : ℤ) - 1)) :
    windowEdge n i ∈ escapeRoute n k 0 ↔ i = 0 ∨ i = 2 * k + 1 := by
  rw [windowEdge_mem_escapeRoute_zero_iff hn]
  have hi' : i ∈ Finset.Icc (0 : ℤ) (0 + (n : ℤ) - 1) := by simpa only [zero_add] using hi
  have h0' : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) (0 + (n : ℤ) - 1) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hk' : 2 * k + 1 ∈ Finset.Icc (0 : ℤ) (0 + (n : ℤ) - 1) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h1 : (i : ZMod n) = ((0 : ℤ) : ZMod n) ↔ i = 0 := intCast_zmod_eq_iff_of_Icc hi' h0'
  have h2 : (i : ZMod n) = ((2 * k + 1 : ℤ) : ZMod n) ↔ i = 2 * k + 1 :=
    intCast_zmod_eq_iff_of_Icc hi' hk'
  rw [Int.cast_zero] at h1
  rw [h1, h2]

/-! ### Connectedness and triangle convexity of $S_{n, k, j}$, $C_n^2$, and window cycle -/

private lemma connected_stripGraphWithTails_zero {n : ℕ} (hn : 5 ≤ n) {k : ℤ} (hk₀ : 0 ≤ k)
    (hk₁ : k ≤ ⌈((n : ℚ) - 2) / 2⌉) :
    (stripGraphWithTails n k 0).Connected := by
  rw [ceil_sub_two_div_two_eq (by omega)] at hk₁
  have hk_le : 2 * k + 1 ≤ (n : ℤ) := by omega
  let G := stripGraphWithTails n k 0
  have hne0 : NeZero n := ⟨by omega⟩
  suffices hreach : ∀ m : ℕ, m < n → G.Reachable 0 (m : ZMod n) by
    have hv : ∀ v : ZMod n, G.Reachable 0 v := fun v ↦ by
      simpa only [ZMod.natCast_zmod_val] using hreach v.val (ZMod.val_lt v)
    exact Connected.mk fun u v ↦ (hv u).symm.trans (hv v)
  intro m hm
  rcases eq_or_lt_of_le hk_le with hkeq | hklt
  · have hstep : ∀ t : ℕ, t < n → G.Reachable 0 ((-2 * (t : ℤ) : ℤ) : ZMod n) := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        refine (ih (by omega)).trans (Adj.reachable ?_)
        rw [← mem_edgeSet]
        have hedge : s(((-2 * (t : ℤ) : ℤ) : ZMod n),
            ((-2 * ((t + 1 : ℕ) : ℤ) : ℤ) : ZMod n)) =
            windowEdge n (-2 * ((t + 1 : ℕ) : ℤ)) := by
          rw [windowEdge_def, Sym2.eq_swap]; congr 1; push_cast; ring
        rw [hedge, edgeSet_stripGraphWithTails, Set.mem_sdiff, Finset.mem_coe,
          windowEdge_mem_escapeRoute_zero_iff hn]
        refine ⟨windowEdge_mem_edgeSet hn _, ?_⟩
        rw [hkeq, Int.cast_natCast, ZMod.natCast_self, or_self, ZMod.intCast_zmod_eq_zero_iff_dvd]
        rintro ⟨q, hq⟩
        rw [← hkeq] at hq
        rcases Int.even_or_odd q with ⟨q', rfl⟩ | ⟨q', rfl⟩
        · have ht_eq : -((t + 1 : ℕ) : ℤ) = (2 * k + 1) * q' := by linarith
          have h1 : 1 ≤ ((t + 1 : ℕ) : ℤ) := by omega
          have h2 : ((t + 1 : ℕ) : ℤ) < 2 * k + 1 := by omega
          rcases lt_trichotomy q' 0 with hqneg | rfl | hqpos
          · nlinarith
          · omega
          · nlinarith
        · have hodd_eq : -2 * ((t + 1 : ℕ) : ℤ) = 2 * (2 * k * q' + k + q') + 1 := by
            linear_combination hq
          omega
    let k₀ : ℕ := k.toNat
    have hk₀_eq : (k₀ : ℤ) = k := Int.toNat_of_nonneg hk₀
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rcases eq_or_ne r 0 with rfl | hr0
      · simp
      · have hreach_t := hstep (n - r) (by omega)
        have hcast : ((-2 * ((n - r : ℕ) : ℤ) : ℤ) : ZMod n) = ((r + r : ℕ) : ZMod n) := by
          rw [show ((n - r : ℕ) : ℤ) = (n : ℤ) - (r : ℤ) by omega]
          push_cast; rw [ZMod.natCast_self]; ring
        rwa [hcast] at hreach_t
    · have hreach_t := hstep (k₀ - r) (by omega)
      have hcast : ((-2 * ((k₀ - r : ℕ) : ℤ) : ℤ) : ZMod n) = ((2 * r + 1 : ℕ) : ZMod n) := by
        rw [show -2 * ((k₀ - r : ℕ) : ℤ) = -((n : ℤ)) + ((2 * r + 1 : ℕ) : ℤ) by omega]
        push_cast; rw [ZMod.natCast_self]; ring
      rwa [hcast] at hreach_t
  · let k₀ : ℕ := k.toNat
    have hk₀_eq : (k₀ : ℤ) = k := Int.toNat_of_nonneg hk₀
    have hframe : ∀ i : ℕ, 2 * k₀ + 2 ≤ i → i ≤ n →
        G.Adj (i : ZMod n) ((i + 1 : ℕ) : ZMod n) := by
      intro i hi₁ hi₂
      rw [← mem_edgeSet]
      have hedge : s((i : ZMod n), ((i + 1 : ℕ) : ZMod n)) = frameEdge n i := by
        rw [frameEdge_def]; push_cast; rfl
      rw [hedge, edgeSet_stripGraphWithTails, Set.mem_sdiff, Finset.mem_coe,
        frameEdge_mem_escapeRoute_zero_iff_of_Icc hn hk_le
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      exact ⟨frameEdge_mem_edgeSet hn i, by omega⟩
    have hwin : ∀ i : ℕ, 1 ≤ i → i ≤ 2 * k₀ →
        G.Adj (i : ZMod n) ((i + 2 : ℕ) : ZMod n) := by
      intro i hi₁ hi₂
      rw [← mem_edgeSet]
      have hedge : s((i : ZMod n), ((i + 2 : ℕ) : ZMod n)) = windowEdge n i := by
        rw [windowEdge_def]; push_cast; rfl
      rw [hedge, edgeSet_stripGraphWithTails, Set.mem_sdiff, Finset.mem_coe,
        windowEdge_mem_escapeRoute_zero_iff_of_lt hn hk₀ hklt
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      exact ⟨windowEdge_mem_edgeSet hn i, by omega⟩
    have hreach_one : G.Reachable 0 1 := by
      simpa only [ZMod.natCast_self, Nat.cast_add, Nat.cast_one, zero_add] using
        (hframe n (by omega) le_rfl).reachable
    have hreach_odd : ∀ r : ℕ, r ≤ k₀ → G.Reachable 0 ((2 * r + 1 : ℕ) : ZMod n) := by
      intro r hr
      induction r with
      | zero => simpa using hreach_one
      | succ r ih =>
        refine (ih (by omega)).trans (Adj.reachable ?_)
        have hadj := hwin (2 * r + 1) (by omega) (by omega)
        rwa [show 2 * r + 1 + 2 = 2 * (r + 1) + 1 by omega] at hadj
    have hreach_high : ∀ d : ℕ, d ≤ n - (2 * k₀ + 2) →
        G.Reachable 0 ((n - d : ℕ) : ZMod n) := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        refine (ih (by omega)).trans (Adj.reachable ?_)
        have hadj := (hframe (n - (d + 1)) (by omega) (by omega)).symm
        rwa [show n - (d + 1) + 1 = n - d by omega] at hadj
    have hreach_2k2 : G.Reachable 0 ((2 * k₀ + 2 : ℕ) : ZMod n) := by
      have h := hreach_high (n - (2 * k₀ + 2)) le_rfl
      rwa [show n - (n - (2 * k₀ + 2)) = 2 * k₀ + 2 by omega] at h
    have hreach_even : ∀ d : ℕ, d ≤ k₀ →
        G.Reachable 0 ((2 * (k₀ + 1 - d) : ℕ) : ZMod n) := by
      intro d hd
      induction d with
      | zero => simpa [Nat.mul_add] using hreach_2k2
      | succ d ih =>
        refine (ih (by omega)).trans (Adj.reachable ?_)
        have hadj := (hwin (2 * (k₀ + 1 - (d + 1))) (by omega) (by omega)).symm
        rwa [show 2 * (k₀ + 1 - (d + 1)) + 2 = 2 * (k₀ + 1 - d) by omega] at hadj
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · rcases le_or_gt m (2 * k₀ + 1) with hmle | hmgt
      · rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · have h := hreach_even (k₀ + 1 - r) (by omega)
          rwa [show 2 * (k₀ + 1 - (k₀ + 1 - r)) = r + r by omega] at h
        · exact hreach_odd r (by omega)
      · have h := hreach_high (n - m) (by omega)
        rwa [show n - (n - m) = m by omega] at h

/-- For $n \ge 5$ and $0 \le k \le \lceil (n - 2) / 2 \rceil$, every strip graph with tails
$S_{n, k, j}$ is connected. -/
theorem connected_stripGraphWithTails {n : ℕ} (hn : 5 ≤ n) {k : ℤ} (hk₀ : 0 ≤ k)
    (hk₁ : k ≤ ⌈((n : ℚ) - 2) / 2⌉) (j : ℤ) :
    (stripGraphWithTails n k j).Connected := by
  have hiso : stripGraphWithTails n k 0 ≃g stripGraphWithTails n k j := by
    simpa only [zero_add] using stripGraphWithTailsTranslateIso n k 0 j
  exact hiso.connected_iff.mp (connected_stripGraphWithTails_zero hn hk₀ hk₁)

private lemma isTriangleConvex_stripGraphWithTails_zero {n : ℕ} (hn : 5 ≤ n) {k : ℤ}
    (hk₀ : 0 ≤ k) (hk₁ : k ≤ ⌈((n : ℚ) - 2) / 2⌉) :
    IsTriangleConvex n (stripGraphWithTails n k 0) := by
  rw [ceil_sub_two_div_two_eq (by omega)] at hk₁
  have hk_le : 2 * k + 1 ≤ (n : ℤ) := by omega
  let G := stripGraphWithTails n k 0
  rw [isTriangleConvex_iff_forall_Icc hn]
  intro i hi
  rw [Finset.mem_Icc] at hi
  rw [isConvexAtTriangle_def]
  rcases eq_or_lt_of_le hk_le with hkeq | hklt
  · left
    have hall_frames : ∀ r : ℤ, frameEdge n r ∉ G.edgeSet := by
      intro r hr
      rw [edgeSet_stripGraphWithTails, Set.mem_sdiff, Finset.mem_coe] at hr
      apply hr.2
      have hmem : frameEdge n r ∈ frameFinset n := (mem_frameFinset_iff hn).mpr ⟨r, rfl⟩
      rw [frameFinset_def, Finset.mem_image] at hmem
      obtain ⟨m, hm, hmr⟩ := hmem
      rw [← hmr, frameEdge_mem_escapeRoute_zero_iff_of_Icc hn hk_le hm]
      rw [Finset.mem_Icc] at hm; omega
    refine ncard_le_one_of_subset_singleton (x := windowEdge n i) fun e ⟨heT, heG⟩ ↦ ?_
    simp only [Finset.mem_coe, squareCycleTriangle_def, Finset.mem_insert,
      Finset.mem_singleton] at heT
    rcases heT with rfl | rfl | rfl
    · exact False.elim (hall_frames i heG)
    · exact False.elim (hall_frames (i + 1) heG)
    · rfl
  · rcases eq_or_lt_of_le hi.1 with rfl | hi_pos
    · left
      refine ncard_le_one_of_subset_singleton (x := frameEdge n 0) fun e ⟨heT, heG⟩ ↦ ?_
      rw [edgeSet_stripGraphWithTails, Set.mem_sdiff, Finset.mem_coe] at heG
      simp only [Finset.mem_coe, squareCycleTriangle_def, Finset.mem_insert,
        Finset.mem_singleton, zero_add] at heT
      rcases heT with rfl | rfl | rfl
      · rfl
      · exact False.elim (heG.2 ((frameEdge_mem_escapeRoute_zero_iff_of_Icc hn hk_le
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).mpr (by omega)))
      · exact False.elim (heG.2
          ((windowEdge_mem_escapeRoute_zero_iff hn k 0).mpr (Or.inl (by simp))))
    · rcases lt_trichotomy i (2 * k + 1) with hi_lt | rfl | hi_gt
      · left
        refine ncard_le_one_of_subset_singleton (x := windowEdge n i) fun e ⟨heT, heG⟩ ↦ ?_
        rw [edgeSet_stripGraphWithTails, Set.mem_sdiff, Finset.mem_coe] at heG
        simp only [Finset.mem_coe, squareCycleTriangle_def, Finset.mem_insert,
          Finset.mem_singleton] at heT
        rcases heT with rfl | rfl | rfl
        · exact False.elim (heG.2 ((frameEdge_mem_escapeRoute_zero_iff_of_Icc hn hk_le
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).mpr (by omega)))
        · exact False.elim (heG.2 ((frameEdge_mem_escapeRoute_zero_iff_of_Icc hn hk_le
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).mpr (by omega)))
        · rfl
      · left
        refine ncard_le_one_of_subset_singleton (x := frameEdge n (2 * k + 1 + 1))
          fun e ⟨heT, heG⟩ ↦ ?_
        rw [edgeSet_stripGraphWithTails, Set.mem_sdiff, Finset.mem_coe] at heG
        simp only [Finset.mem_coe, squareCycleTriangle_def, Finset.mem_insert,
          Finset.mem_singleton] at heT
        rcases heT with rfl | rfl | rfl
        · exact False.elim (heG.2 ((frameEdge_mem_escapeRoute_zero_iff_of_Icc hn hk_le
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).mpr le_rfl))
        · rfl
        · exact False.elim (heG.2
            ((windowEdge_mem_escapeRoute_zero_iff hn k (2 * k + 1)).mpr (Or.inr rfl)))
      · right
        intro e heT
        simp only [Finset.mem_coe, squareCycleTriangle_def, Finset.mem_insert,
          Finset.mem_singleton] at heT
        rw [edgeSet_stripGraphWithTails, Set.mem_sdiff, Finset.mem_coe]
        rcases heT with rfl | rfl | rfl
        · refine ⟨frameEdge_mem_edgeSet hn i, ?_⟩
          rw [frameEdge_mem_escapeRoute_zero_iff_of_Icc hn hk_le
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]; omega
        · refine ⟨frameEdge_mem_edgeSet hn (i + 1), ?_⟩
          rw [frameEdge_mem_escapeRoute_zero_iff_of_Icc hn hk_le
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]; omega
        · refine ⟨windowEdge_mem_edgeSet hn i, ?_⟩
          rw [windowEdge_mem_escapeRoute_zero_iff_of_lt hn hk₀ hklt
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]; omega

/-- For $n \ge 5$ and $0 \le k \le \lceil (n - 2) / 2 \rceil$, every strip graph with tails
$S_{n, k, j}$ is triangle-convex. -/
theorem isTriangleConvex_stripGraphWithTails {n : ℕ} (hn : 5 ≤ n) {k : ℤ} (hk₀ : 0 ≤ k)
    (hk₁ : k ≤ ⌈((n : ℚ) - 2) / 2⌉) (j : ℤ) :
    IsTriangleConvex n (stripGraphWithTails n k j) := by
  have h := isTriangleConvex_stripGraphWithTails_zero hn hk₀ hk₁
  rw [← isTriangleConvex_map_squareCycleTranslateIso n (stripGraphWithTails n k 0) j,
    map_squareCycleTranslateIso_stripGraphWithTails, zero_add] at h
  exact h

/-- For $n \ge 5$, the square cycle `squareCycleGraph n` is connected. -/
theorem connected_squareCycleGraph {n : ℕ} (hn : 5 ≤ n) : (squareCycleGraph n).Connected := by
  have hk₁ : (0 : ℤ) ≤ ⌈((n : ℚ) - 2) / 2⌉ := by
    rw [ceil_sub_two_div_two_eq (by omega)]; positivity
  exact (connected_stripGraphWithTails hn (le_refl 0) hk₁ 0).mono (stripGraphWithTails_le n 0 0)

/-- For $n \ge 5$, the window circulant graph `windowCycleGraph n` is connected if and only if $n$
is odd. -/
theorem connected_windowCycleGraph_iff_odd {n : ℕ} (hn : 5 ≤ n) :
    (windowCycleGraph n).Connected ↔ Odd n := by
  refine ⟨fun hconn ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · by_contra hnotodd
    obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.mp hnotodd
    have hne0 : NeZero (m + m) := ⟨by omega⟩
    have hstep_parity : ∀ x : ZMod (m + m), (x + 2).val % 2 = x.val % 2 := fun x ↦ by
      have hxlt : x.val < m + m := ZMod.val_lt x
      have h2val : (2 : ZMod (m + m)).val = 2 :=
        by simpa using ZMod.val_natCast_of_lt (n := m + m) (a := 2) (by omega)
      rw [ZMod.val_add, h2val]
      rcases lt_or_ge (x.val + 2) (m + m) with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have hlt2 : x.val + 2 - (m + m) < m + m := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]; omega
    have hadj_parity : ∀ {u v : ZMod (m + m)},
        (windowCycleGraph (m + m)).Adj u v → u.val % 2 = v.val % 2 := fun {u v} hadj ↦ by
      rw [windowCycleGraph_adj] at hadj
      rcases hadj.2 with h | h
      · rw [show u = v + 2 by linear_combination h, hstep_parity]
      · rw [show v = u + 2 by linear_combination h, hstep_parity]
    have hwalk_parity : ∀ {u v : ZMod (m + m)},
        (windowCycleGraph (m + m)).Walk u v → u.val % 2 = v.val % 2 := fun p ↦ by
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (hadj_parity hadj).trans ih
    obtain ⟨p⟩ := hconn.preconnected (0 : ZMod (m + m)) (1 : ZMod (m + m))
    have h01 := hwalk_parity p
    have h1val : (1 : ZMod (m + m)).val = 1 := by
      simpa using ZMod.val_natCast_of_lt (n := m + m) (a := 1) (by omega)
    rw [ZMod.val_zero, h1val] at h01; omega
  · have hk₀ : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
    have hk₁ : (k : ℤ) ≤ ⌈((n : ℚ) - 2) / 2⌉ := by
      rw [ceil_sub_two_div_two_eq (by omega)]; omega
    have hle : stripGraphWithTails n k 0 ≤ windowCycleGraph n := by
      rw [← edgeSet_subset_edgeSet, edgeSet_stripGraphWithTails,
        edgeSet_squareCycleGraph_eq_union hn, edgeSet_windowCycleGraph hn]
      rintro e ⟨he_union, he_not_esc⟩
      rcases he_union with hf | hw
      · exfalso; apply he_not_esc
        rw [Finset.mem_coe] at hf ⊢; rw [frameFinset_def, Finset.mem_image] at hf
        obtain ⟨i, hi, rfl⟩ := hf
        rw [frameEdge_mem_escapeRoute_zero_iff_of_Icc hn (by omega) hi]
        rw [Finset.mem_Icc] at hi; omega
      · exact hw
    exact (connected_stripGraphWithTails hn hk₀ hk₁ 0).mono hle

end Papers.arxiv_2302_09283

end
