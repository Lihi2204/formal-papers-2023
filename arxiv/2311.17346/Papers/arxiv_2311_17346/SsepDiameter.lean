module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xusheng Zhang, Werner Krauth, "Diameters of
   symmetric and lifted simple exclusion models", arXiv:2311.17346 (v1),
   https://arxiv.org/abs/2311.17346, DOI: https://doi.org/10.1007/s10955-024-03312-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2311_17346.SsepUpper

/-!
# Exact Diameters of Hard-Wall and Periodic SSEP

Formalization under standard Lean axioms of Theorem 1, Remark 1, and Table 1 for the hard-wall
and periodic Symmetric Simple Exclusion Process (SSEP) on `L` sites with `N ≤ L` particles.

## Main declarations

- `Papers.«arxiv-2311.17346».le_ssepHardWallGraph_diam`,
  `Papers.«arxiv-2311.17346».ssepHardWallGraph_diam`: exact hard-wall SSEP diameter `N * (L - N)`
  and connectivity for `N ≤ L`.
- `Papers.«arxiv-2311.17346».ssepPeriodicGraph_diam_le_half`,
  `Papers.«arxiv-2311.17346».le_ssepPeriodicGraph_diam`,
  `Papers.«arxiv-2311.17346».ssepPeriodicGraph_diam`: matching upper and lower bounds establishing
  connectivity and exact periodic SSEP diameter `(N * (L - N) + 1) / 2` for `N ≤ L`.
- `Papers.«arxiv-2311.17346».ssep_diameters`,
  `Papers.«arxiv-2311.17346».ssep_diameters_ceil`: combined Theorem 1 statements in integer division
  and rational ceiling forms.
- `Papers.«arxiv-2311.17346».ssepPeriodicWitnessWalk`: constructive walk witness between any two
  periodic SSEP configurations of length at most `(N * (L - N) + 1) / 2`.
- `Papers.«arxiv-2311.17346».table1_ssep_diam_verification`: verification of all 51 entries of
  Table 1 (`L = 4..12`, `1 ≤ N ≤ min L 6`).

## Source correspondence

- `LTASEPDiameterArxiv.tex`:
  - Section 2.1 (`\label{thm:diamSSEP}`, `\label{equ:SSEPHardWall}`, `\label{equ:SSEPPeriodic}`,
    `.tex:376-388`):
    `le_ssepHardWallGraph_diam`, `ssepHardWallGraph_diam`, `ssepPeriodicGraph_diam_le_half`,
    `le_ssepPeriodicGraph_diam`, `ssepPeriodicGraph_diam`, `ssep_diameters`, `ssep_diameters_ceil`.
  - Section 2.1 (Remark 1, `.tex:679-685`): `ssepPeriodicWitnessWalk`.
  - Section 2.1 (`\label{tab:DiameterSSEP}`, `.tex:354-374`): `table1_ssep_diam_verification`.
-/

public section

open Finset Function
open scoped BigOperators

namespace Papers.arxiv_2311_17346

private def walkCast {V : Type*} {G : SimpleGraph V} {a a' b b' : V}
    (ha : a = a') (hb : b = b') (w : G.Walk a b) : G.Walk a' b' :=
  ha ▸ hb ▸ w

@[simp]
private lemma length_walkCast {V : Type*} {G : SimpleGraph V} {a a' b b' : V}
    (ha : a = a') (hb : b = b') (w : G.Walk a b) :
    (walkCast ha hb w).length = w.length := by
  subst ha hb
  rfl

@[simp]
private lemma support_walkCast {V : Type*} {G : SimpleGraph V} {a a' b b' : V}
    (ha : a = a') (hb : b = b') (w : G.Walk a b) :
    (walkCast ha hb w).support = w.support := by
  subst ha hb
  rfl

private lemma iso_diam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : H.diam = G.diam := by
  have h1 : H.ediam ≤ G.ediam := by
    refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
    simpa [φ.edist_eq] using G.edist_le_ediam (u := φ.symm u) (v := φ.symm v)
  have h2 : G.ediam ≤ H.ediam := by
    refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
    rw [← φ.edist_eq u v]
    exact H.edist_le_ediam
  rw [SimpleGraph.diam, SimpleGraph.diam, le_antisymm h1 h2]

private lemma int_mul_add_one_nonneg (u : ℤ) : 0 ≤ u * (u + 1) := by
  rcases le_or_gt 0 u with hu | hu
  · exact mul_nonneg hu (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos hu.le (by omega)

/-! ### 1. Hard-wall SSEP diameter (`equ:SSEPHardWall`) -/

private def siteSum {N L : ℕ} (x : SsepConfig N L) : ℤ :=
  ∑ s ∈ x.sites, (s.val : ℤ)

private lemma siteSum_le_of_adj {N L : ℕ} {x y : SsepConfig N L}
    (hadj : (ssepHardWallGraph N L).Adj x y) :
    siteSum y ≤ siteSum x + 1 := by
  rcases hadj with ⟨u, v, huv, hu, hv, hy⟩
  have hv_er : v ∉ x.sites.erase u := fun h ↦ hv (Finset.erase_subset u x.sites h)
  have hsum_y : siteSum y = (v.val : ℤ) + ∑ s ∈ x.sites.erase u, (s.val : ℤ) := by
    rw [siteSum, hy, Finset.sum_insert hv_er]
  have hsum_x : (u.val : ℤ) + ∑ s ∈ x.sites.erase u, (s.val : ℤ) = siteSum x :=
    Finset.add_sum_erase x.sites (fun s : Fin L ↦ (s.val : ℤ)) hu
  rcases huv with huv | hvu <;> omega

private lemma siteSum_le_of_walk {N L : ℕ} {x y : SsepConfig N L}
    (w : (ssepHardWallGraph N L).Walk x y) :
    siteSum y ≤ siteSum x + (w.length : ℤ) := by
  induction w with
  | nil => simp
  | @cons a b c hab w_tail ih =>
    have hstep := siteSum_le_of_adj hab
    rw [SimpleGraph.Walk.length_cons]
    omega

private lemma siteSum_ssepLeftPacked (N L : ℕ) (hNL : N ≤ L) :
    siteSum (ssepLeftPacked N L hNL) = ∑ i ∈ Finset.range N, (i : ℤ) := by
  rw [siteSum]
  change ∑ s ∈ (Finset.range N).attach.image
    (fun i ↦ (⟨i.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp i.2) hNL⟩ : Fin L)),
    (s.val : ℤ) = ∑ i ∈ Finset.range N, (i : ℤ)
  rw [Finset.sum_image]
  · simp [Finset.sum_attach]
  · intro a _ b _ hab
    exact Subtype.ext (Fin.mk.inj hab)

private lemma siteSum_ssepRightPacked (N L : ℕ) (hNL : N ≤ L) :
    siteSum (ssepRightPacked N L hNL) =
      siteSum (ssepLeftPacked N L hNL) + ((N * (L - N) : ℕ) : ℤ) := by
  rw [siteSum]
  change ∑ s ∈ (Finset.range N).attach.image
    (fun i ↦ (⟨L - N + i.1, by have := Finset.mem_range.mp i.2; omega⟩ : Fin L)),
    (s.val : ℤ) = siteSum (ssepLeftPacked N L hNL) + ((N * (L - N) : ℕ) : ℤ)
  rw [Finset.sum_image]
  · rw [Finset.sum_attach (Finset.range N) (fun x ↦ ((L - N + x : ℕ) : ℤ))]
    have hcast : ∑ x ∈ Finset.range N, ((L - N + x : ℕ) : ℤ) =
        ∑ x ∈ Finset.range N, (((L - N : ℕ) : ℤ) + (x : ℤ)) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      omega
    rw [hcast, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← siteSum_ssepLeftPacked N L hNL]
    push_cast
    ring
  · intro a _ b _ hab
    exact Subtype.ext (by have := Fin.mk.inj hab; omega)

/-- Lower bound `N * (L - N) ≤ diam` for the hard-wall SSEP transition graph when `N ≤ L`. -/
theorem le_ssepHardWallGraph_diam {N L : ℕ} (hNL : N ≤ L) :
    N * (L - N) ≤ (ssepHardWallGraph N L).diam := by
  by_cases hEq : N = L
  · subst hEq
    simp
  · have hconn := ssepHardWallGraph_connected hNL
    have : Nonempty (SsepConfig N L) := ⟨ssepLeftPacked N L hNL⟩
    let x := ssepLeftPacked N L hNL
    let y := ssepRightPacked N L hNL
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist x y
    have hwalk := siteSum_le_of_walk w
    have hdiff := siteSum_ssepRightPacked N L hNL
    have hlen : N * (L - N) ≤ w.length := by
      change siteSum y = siteSum x + ((N * (L - N) : ℕ) : ℤ) at hdiff
      omega
    have hne : (ssepHardWallGraph N L).ediam ≠ ⊤ :=
      (ssepHardWallGraph N L).connected_iff_ediam_ne_top.mp hconn
    exact hlen.trans (hw ▸ (ssepHardWallGraph N L).dist_le_diam hne)

/-- Connectivity and exact diameter `N * (L - N)` of the hard-wall SSEP transition graph for
`N ≤ L`. -/
theorem ssepHardWallGraph_diam {N L : ℕ} (hNL : N ≤ L) :
    (ssepHardWallGraph N L).Connected ∧ (ssepHardWallGraph N L).diam = N * (L - N) :=
  ⟨ssepHardWallGraph_connected hNL,
    le_antisymm (ssepHardWallGraph_diam_le hNL) (le_ssepHardWallGraph_diam hNL)⟩

/-! ### 2. Periodic SSEP diameter upper bound (`equ:SSEPPeriodic`) -/

private lemma arc_split_bound_le_half {N L m k : ℕ} (hmL : m ≤ L)
    (hm : m = L / 2 ∨ m = L / 2 + 1) (hkm : k ≤ m) (hkN : k ≤ N)
    (hNkLm : N - k ≤ L - m) :
    k * (m - k) + (N - k) * ((L - m) - (N - k)) ≤ (N * (L - N) + 1) / 2 := by
  have hNL : N ≤ L := by omega
  set q : ℕ := L / 2
  have hL_cases : L = 2 * q ∨ L = 2 * q + 1 := by omega
  suffices h2 :
      ((2 * (k * (m - k) + (N - k) * ((L - m) - (N - k))) : ℕ) : ℤ) ≤
        ((N * (L - N) + 1 : ℕ) : ℤ) by
    omega
  push_cast [hkm, hkN, hmL, hNkLm, hNL]
  rcases hL_cases with hLeven | hLodd <;> rcases hm with hm0 | hm1
  · have hLZ : (L : ℤ) = 2 * (q : ℤ) := by exact_mod_cast hLeven
    have hmZ : (m : ℤ) = (q : ℤ) := by exact_mod_cast hm0
    have hsq : 0 ≤ (2 * (k : ℤ) - (N : ℤ)) ^ 2 := sq_nonneg _
    rw [hLZ, hmZ]
    nlinarith
  · have hLZ : (L : ℤ) = 2 * (q : ℤ) := by exact_mod_cast hLeven
    have hmZ : (m : ℤ) = (q : ℤ) + 1 := by exact_mod_cast hm1
    have hsq : 0 ≤ (2 * (k : ℤ) - (N : ℤ) - 1) ^ 2 := sq_nonneg _
    rw [hLZ, hmZ]
    nlinarith
  · have hLZ : (L : ℤ) = 2 * (q : ℤ) + 1 := by exact_mod_cast hLodd
    have hmZ : (m : ℤ) = (q : ℤ) := by exact_mod_cast hm0
    have hprod := int_mul_add_one_nonneg (2 * (k : ℤ) - (N : ℤ))
    rw [hLZ, hmZ]
    nlinarith
  · have hLZ : (L : ℤ) = 2 * (q : ℤ) + 1 := by exact_mod_cast hLodd
    have hmZ : (m : ℤ) = (q : ℤ) + 1 := by exact_mod_cast hm1
    have hprod := int_mul_add_one_nonneg (2 * (k : ℤ) - (N : ℤ) - 1)
    rw [hLZ, hmZ]
    nlinarith

/-- Connectivity and tight diameter upper bound `(N * (L - N) + 1) / 2` for the periodic SSEP
transition graph when `N ≤ L`. -/
theorem ssepPeriodicGraph_diam_le_half {N L : ℕ} (hNL : N ≤ L) :
    (ssepPeriodicGraph N L).Connected ∧
      (ssepPeriodicGraph N L).diam ≤ (N * (L - N) + 1) / 2 := by
  refine ⟨ssepPeriodicGraph_connected hNL, ?_⟩
  have : Nonempty (SsepConfig N L) := ⟨ssepLeftPacked N L hNL⟩
  obtain ⟨x, y, hxy⟩ := (ssepPeriodicGraph N L).exists_dist_eq_diam
  rw [← hxy]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have hN0 : N = 0 := Nat.le_zero.mp hNL
    subst hN0
    have heq : x = y := by
      ext s
      exact False.elim (Fin.elim0 s)
    simp [heq]
  · obtain ⟨a, m, hm, hmL, hcard⟩ := exists_periodicArc_eq_card hL x y
    set A : Finset (Fin L) := periodicArc L a m
    set k : ℕ := (x.sites ∩ A).card
    have hkm : k ≤ m :=
      (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_periodicArc a hmL)
    have hkN : k ≤ N :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq x.card_eq
    have hNkLm : N - k ≤ L - m := by
      have hx_split := Finset.card_inter_add_card_sdiff x.sites A
      rw [x.card_eq] at hx_split
      have hsub : x.sites \ A ⊆ Finset.univ \ A :=
        Finset.sdiff_subset_sdiff (Finset.subset_univ x.sites) (Subset.refl A)
      have hcard_compl : (Finset.univ \ A).card = L - m := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          card_periodicArc a hmL]
      have hle := (Finset.card_le_card hsub).trans_eq hcard_compl
      omega
    exact (ssepPeriodic_dist_le_add_of_periodicArc hL hmL a rfl hcard.symm).trans
      (arc_split_bound_le_half hmL hm hkm hkN hNkLm)

/-! ### 3. Periodic SSEP diameter lower bound (`equ:SSEPPeriodic`) -/

private def projSite (L : ℕ) (hL : 0 < L) (m : ℤ) : Fin L :=
  ⟨(m % (L : ℤ)).toNat, by
    have h1 : 0 ≤ m % (L : ℤ) := Int.emod_nonneg m (by omega)
    have h2 : m % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos m (by omega)
    omega⟩

private lemma projSite_val (L : ℕ) (hL : 0 < L) (m : ℤ) :
    ((projSite L hL m).val : ℤ) = m % (L : ℤ) := by
  have h1 : 0 ≤ m % (L : ℤ) := Int.emod_nonneg m (by omega)
  dsimp [projSite]
  omega

private lemma projSite_add_one (L : ℕ) (hL : 0 < L) (m : ℤ) :
    (projSite L hL (m + 1)).val = ((projSite L hL m).val + 1) % L := by
  zify
  simp only [projSite_val, Int.add_emod, Int.emod_emod]

private lemma projSite_add_mul (L : ℕ) (hL : 0 < L) (m q : ℤ) :
    projSite L hL (m + q * (L : ℤ)) = projSite L hL m := by
  ext
  zify
  rw [projSite_val, projSite_val, Int.add_mul_emod_self_right]

private lemma projSite_eq_imp {L : ℕ} (hL : 0 < L) {a b : ℤ}
    (hab : a ≤ b) (hba : b < a + (L : ℤ)) (h : projSite L hL a = projSite L hL b) :
    a = b := by
  have hmod : a % (L : ℤ) = b % (L : ℤ) := by
    rw [← projSite_val L hL a, ← projSite_val L hL b, h]
  have hdiff : (b - a) % (L : ℤ) = 0 := by
    rw [Int.sub_emod, hmod, sub_self, Int.zero_emod]
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at hdiff
  omega

private lemma fin_eq_of_add_one_mod_eq {L : ℕ} {a b : Fin L}
    (h : (a.val + 1) % L = (b.val + 1) % L) : a = b := by
  ext
  have ha := a.isLt
  have hb := b.isLt
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt ha) with ha1 | ha1 <;>
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hb) with hb1 | hb1
  · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at h
    omega
  · have hb1' : b.val + 1 = L := hb1
    rw [Nat.mod_eq_of_lt ha1, hb1', Nat.mod_self] at h
    omega
  · have ha1' : a.val + 1 = L := ha1
    rw [ha1', Nat.mod_self, Nat.mod_eq_of_lt hb1] at h
    omega
  · omega

private structure PeriodicLiftInv (N L : ℕ) (hL : 0 < L)
    (cur : SsepConfig N L) (z : Fin N → ℤ) : Prop where
  strictMono : StrictMono z
  wrap : ∀ i j : Fin N, z i < z j + (L : ℤ)
  mem : ∀ i : Fin N, projSite L hL (z i) ∈ cur.sites

private lemma PeriodicLiftInv.inj_proj {N L : ℕ} {hL : 0 < L}
    {cur : SsepConfig N L} {z : Fin N → ℤ} (hinv : PeriodicLiftInv N L hL cur z) :
    Function.Injective (fun i : Fin N ↦ projSite L hL (z i)) := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have h1 : z i ≤ z j := (hinv.strictMono hlt).le
    have h2 : z j < z i + (L : ℤ) := hinv.wrap j i
    exact False.elim ((hinv.strictMono hlt).ne (projSite_eq_imp hL h1 h2 hij))
  · rfl
  · have h1 : z j ≤ z i := (hinv.strictMono hgt).le
    have h2 : z i < z j + (L : ℤ) := hinv.wrap i j
    exact False.elim ((hinv.strictMono hgt).ne (projSite_eq_imp hL h1 h2 hij.symm))

private lemma PeriodicLiftInv.exists_eq_proj {N L : ℕ} {hL : 0 < L}
    {cur : SsepConfig N L} {z : Fin N → ℤ} (hinv : PeriodicLiftInv N L hL cur z)
    {u : Fin L} (hu : u ∈ cur.sites) :
    ∃ i : Fin N, projSite L hL (z i) = u := by
  let S : Finset (Fin L) := Finset.univ.image (fun i : Fin N ↦ projSite L hL (z i))
  have hsub : S ⊆ cur.sites := Finset.image_subset_iff.mpr fun i _ ↦ hinv.mem i
  have hcard : cur.sites.card ≤ S.card := by
    rw [Finset.card_image_of_injective _ hinv.inj_proj, Finset.card_univ, Fintype.card_fin,
      cur.card_eq]
  have heq : S = cur.sites := Finset.eq_of_subset_of_card_le hsub hcard
  have huS : u ∈ S := heq ▸ hu
  rcases Finset.mem_image.mp huS with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

private lemma update_mem_of_hop {N L : ℕ} {hL : 0 < L}
    {cur nxt : SsepConfig N L} {z : Fin N → ℤ} (hinv : PeriodicLiftInv N L hL cur z)
    {i₀ : Fin N} {v : Fin L} {dz : ℤ}
    (hv_proj : projSite L hL (z i₀ + dz) = v)
    (hnxt : nxt.sites = insert v (cur.sites.erase (projSite L hL (z i₀)))) :
    ∀ i : Fin N, projSite L hL (Function.update z i₀ (z i₀ + dz) i) ∈ nxt.sites := by
  intro i
  rw [hnxt]
  by_cases hi : i = i₀
  · subst hi
    rw [Function.update_self, hv_proj]
    exact Finset.mem_insert_self v _
  · rw [Function.update_of_ne hi]
    exact Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨hinv.inj_proj.ne hi, hinv.mem i⟩)

private lemma update_cost_le {N : ℕ} (z : Fin N → ℤ) (i₀ : Fin N) {dz : ℤ}
    (hdz : Int.natAbs dz ≤ 1) :
    ∑ i : Fin N, Int.natAbs (Function.update z i₀ (z i₀ + dz) i - (i.val : ℤ)) ≤
      (∑ i : Fin N, Int.natAbs (z i - (i.val : ℤ))) + 1 := by
  have h1 := Finset.add_sum_erase Finset.univ
    (fun i : Fin N ↦ Int.natAbs (Function.update z i₀ (z i₀ + dz) i - (i.val : ℤ)))
    (Finset.mem_univ i₀)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun i : Fin N ↦ Int.natAbs (z i - (i.val : ℤ)))
    (Finset.mem_univ i₀)
  have hrest : ∑ i ∈ Finset.univ.erase i₀,
      Int.natAbs (Function.update z i₀ (z i₀ + dz) i - (i.val : ℤ)) =
      ∑ i ∈ Finset.univ.erase i₀, Int.natAbs (z i - (i.val : ℤ)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [Function.update_self, hrest] at h1
  omega

private lemma periodic_lift_step {N L : ℕ} {hL : 0 < L}
    {cur nxt : SsepConfig N L} {z : Fin N → ℤ} (hinv : PeriodicLiftInv N L hL cur z)
    (hadj : (ssepPeriodicGraph N L).Adj cur nxt) :
    ∃ z' : Fin N → ℤ, PeriodicLiftInv N L hL nxt z' ∧
      ∑ i : Fin N, Int.natAbs (z' i - (i.val : ℤ)) ≤
        (∑ i : Fin N, Int.natAbs (z i - (i.val : ℤ))) + 1 := by
  rcases hadj with ⟨u, v, huv, hu, hv, hnxt⟩
  obtain ⟨i₀, rfl⟩ := hinv.exists_eq_proj hu
  rcases huv with huv | hvu
  · have hv_proj : projSite L hL (z i₀ + 1) = v := by
      ext
      rw [projSite_add_one, huv]
    let z' := Function.update z i₀ (z i₀ + 1)
    refine ⟨z', ⟨?_, ?_, update_mem_of_hop hinv hv_proj hnxt⟩,
      update_cost_le z i₀ (by decide)⟩
    · intro a b hab
      by_cases ha : a = i₀ <;> by_cases hb : b = i₀
      · subst ha hb
        exact False.elim (lt_irrefl _ hab)
      · subst ha
        dsimp [z']
        rw [Function.update_self, Function.update_of_ne hb]
        have hlt : z a < z b := hinv.strictMono hab
        by_contra! hge
        have heq : z a + 1 = z b := by omega
        have hvmem : v ∈ cur.sites := by
          rw [← hv_proj, heq]
          exact hinv.mem b
        exact hv hvmem
      · subst hb
        dsimp [z']
        rw [Function.update_of_ne ha, Function.update_self]
        exact lt_trans (hinv.strictMono hab) (lt_add_one (z b))
      · dsimp [z']
        rw [Function.update_of_ne ha, Function.update_of_ne hb]
        exact hinv.strictMono hab
    · intro a b
      by_cases ha : a = i₀
      · subst ha
        dsimp [z']
        rw [Function.update_self]
        by_cases hb : b = a
        · subst hb
          rw [Function.update_self]
          omega
        · rw [Function.update_of_ne hb]
          have hlt : z a < z b + (L : ℤ) := hinv.wrap a b
          by_contra! hge
          have heq : z a + 1 = z b + (L : ℤ) := by omega
          have hvmem : v ∈ cur.sites := by
            rw [← hv_proj, heq, ← one_mul (L : ℤ), projSite_add_mul]
            exact hinv.mem b
          exact hv hvmem
      · dsimp [z']
        rw [Function.update_of_ne ha]
        have hlt : z a < z b + (L : ℤ) := hinv.wrap a b
        by_cases hb : b = i₀
        · subst hb
          rw [Function.update_self]
          omega
        · rw [Function.update_of_ne hb]
          exact hlt
  · have hv_proj : projSite L hL (z i₀ + (-1)) = v := by
      apply fin_eq_of_add_one_mod_eq
      rw [← projSite_add_one L hL (z i₀ + (-1))]
      have h1 : z i₀ + (-1) + 1 = z i₀ := by ring
      rw [h1, hvu]
    let z' := Function.update z i₀ (z i₀ + (-1))
    refine ⟨z', ⟨?_, ?_, update_mem_of_hop hinv hv_proj hnxt⟩,
      update_cost_le z i₀ (by decide)⟩
    · intro a b hab
      by_cases ha : a = i₀ <;> by_cases hb : b = i₀
      · subst ha hb
        exact False.elim (lt_irrefl _ hab)
      · subst ha
        dsimp [z']
        rw [Function.update_self, Function.update_of_ne hb]
        exact lt_trans (by omega) (hinv.strictMono hab)
      · subst hb
        dsimp [z']
        rw [Function.update_of_ne ha, Function.update_self]
        have hlt : z a < z b := hinv.strictMono hab
        by_contra! hge
        have heq : z a = z b + (-1) := by omega
        have hvmem : v ∈ cur.sites := by
          rw [← hv_proj, ← heq]
          exact hinv.mem a
        exact hv hvmem
      · dsimp [z']
        rw [Function.update_of_ne ha, Function.update_of_ne hb]
        exact hinv.strictMono hab
    · intro a b
      by_cases hb : b = i₀
      · subst hb
        dsimp [z']
        rw [Function.update_self]
        by_cases ha : a = b
        · subst ha
          rw [Function.update_self]
          omega
        · rw [Function.update_of_ne ha]
          have hlt : z a < z b + (L : ℤ) := hinv.wrap a b
          by_contra! hge
          have heq : z a = z b + (-1) + 1 * (L : ℤ) := by omega
          have hvmem : v ∈ cur.sites := by
            rw [← hv_proj, ← projSite_add_mul L hL (z b + (-1)) 1, ← heq]
            exact hinv.mem a
          exact hv hvmem
      · dsimp [z']
        rw [Function.update_of_ne hb]
        have hlt : z a < z b + (L : ℤ) := hinv.wrap a b
        by_cases ha : a = i₀
        · subst ha
          rw [Function.update_self]
          omega
        · rw [Function.update_of_ne ha]
          exact hlt

private lemma periodic_lift_walk {N L : ℕ} {hL : 0 < L}
    {x y : SsepConfig N L} (w : (ssepPeriodicGraph N L).Walk x y)
    {z : Fin N → ℤ} (hinv : PeriodicLiftInv N L hL x z) :
    ∃ z' : Fin N → ℤ, PeriodicLiftInv N L hL y z' ∧
      ∑ i : Fin N, Int.natAbs (z' i - (i.val : ℤ)) ≤
        (∑ i : Fin N, Int.natAbs (z i - (i.val : ℤ))) + w.length := by
  induction w generalizing z with
  | nil => exact ⟨z, hinv, by simp⟩
  | @cons a b c hab w_tail ih =>
    obtain ⟨zb, hzb, hstep⟩ := periodic_lift_step hinv hab
    obtain ⟨zc, hzc, htail⟩ := ih hzb
    rw [SimpleGraph.Walk.length_cons]
    exact ⟨zc, hzc, by omega⟩

private lemma strictMono_int_spacing {N : ℕ} {z : Fin N → ℤ} (hz : StrictMono z)
    {a b : Fin N} (hab : a ≤ b) :
    z a + ((b.val : ℤ) - (a.val : ℤ)) ≤ z b := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
  induction d generalizing a b with
  | zero =>
    have hab' : a = b := Fin.ext (by omega)
    subst hab'
    simp
  | succ d ih =>
    have hltN : a.val + d < N := by omega
    let b' : Fin N := ⟨a.val + d, hltN⟩
    have hab' : a ≤ b' := Fin.mk_le_mk.mpr (by omega)
    have hb'b : b' < b := Fin.mk_lt_mk.mpr (by omega)
    have hih := ih hab' rfl
    have hstep := hz hb'b
    dsimp [b'] at hih hstep
    omega

private lemma card_filter_lt_val {N : ℕ} (k : ℕ) (hk : k ≤ N) :
    (Finset.univ.filter (fun j : Fin N ↦ j.val < k)).card = k := by
  have himg : (Finset.range k).attach.image
      (fun t ↦ (⟨t.1, lt_of_lt_of_le (Finset.mem_range.mp t.2) hk⟩ : Fin N)) =
      Finset.univ.filter (fun j : Fin N ↦ j.val < k) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_range, Finset.mem_filter, Finset.mem_univ, Fin.ext_iff]
    exact ⟨fun ⟨a, ha, haj⟩ ↦ haj ▸ ha, fun hj ↦ ⟨j.val, hj, rfl⟩⟩
  rw [← himg, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Subtype.ext (Fin.mk.inj hab)

private lemma card_mul_le_sum_natAbs {N : ℕ} (F : Finset (Fin N)) (z : Fin N → ℤ) (c : ℤ)
    (hc : ∀ i ∈ F, c ≤ (Int.natAbs (z i - (i.val : ℤ)) : ℤ)) :
    (F.card : ℤ) * c ≤ ∑ i ∈ F, (Int.natAbs (z i - (i.val : ℤ)) : ℤ) := by
  calc
    (F.card : ℤ) * c = ∑ _i ∈ F, c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ F, (Int.natAbs (z i - (i.val : ℤ)) : ℤ) := Finset.sum_le_sum hc

private lemma endpoint_arith_neg2 {N L s sumAbs : ℤ} (hN : 0 ≤ N) (hs : 2 * s ≤ L)
    (htot : N * (L - s) ≤ sumAbs) :
    N * (L - N) ≤ 2 * sumAbs := by
  have h1 : N * L ≤ 2 * N * (L - s) := by nlinarith
  have h2 : 0 ≤ N * N := mul_self_nonneg N
  nlinarith

private lemma endpoint_arith_neg1 {N L s k sumAbs : ℤ}
    (hL : L = 2 * s ∨ L = 2 * s + 1)
    (htot : k * (L - s - N + k) + (N - k) * (s - k) ≤ sumAbs) :
    N * (L - N) ≤ 2 * sumAbs := by
  rcases hL with rfl | rfl
  · have hsq : 0 ≤ (N - 2 * k) ^ 2 := sq_nonneg _
    nlinarith
  · have hprod := int_mul_add_one_nonneg (N - 2 * k - 1)
    nlinarith

private lemma endpoint_arith_nonneg {N L s k sumAbs : ℤ} (hN : 1 ≤ N) (h2NL : 2 * N ≤ L)
    (hkN : k ≤ N) (hL : L = 2 * s ∨ L = 2 * s + 1)
    (htot : k * s + (N - k) * (L + s - k) ≤ sumAbs) :
    N * (L - N) ≤ 2 * sumAbs := by
  rcases hL with rfl | rfl
  · have h1 : 0 ≤ (N - k) * (2 * s - 2 * N) := mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ N * N := mul_self_nonneg N
    nlinarith
  · have h1 : 0 ≤ (N - k) * (2 * s + 1 - 2 * N) := mul_nonneg (by omega) (by omega)
    have h2 : N ≤ N * N := by nlinarith
    nlinarith

private lemma periodic_endpoint_cost {N L : ℕ} (hN : 0 < N) (h2NL : 2 * N ≤ L)
    {y : SsepConfig N L} (hy : ∀ j : Fin L, j ∈ y.sites ↔ L / 2 ≤ j.val ∧ j.val < L / 2 + N)
    {z : Fin N → ℤ} (hinv : PeriodicLiftInv N L (by omega) y z) :
    (N * (L - N) + 1) / 2 ≤ ∑ i : Fin N, Int.natAbs (z i - (i.val : ℤ)) := by
  have hL : 0 < L := by omega
  set s : ℕ := L / 2
  have hsN : N ≤ s := by omega
  have hsNL : s + N ≤ L := by omega
  have hmod_bounds : ∀ i : Fin N,
      (s : ℤ) ≤ z i % (L : ℤ) ∧ z i % (L : ℤ) < (s : ℤ) + (N : ℤ) := by
    intro i
    have hmem := (hy (projSite L hL (z i))).mp (hinv.mem i)
    have hval := projSite_val L hL (z i)
    omega
  let i₀ : Fin N := ⟨0, hN⟩
  let iLast : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  set q : ℤ := z i₀ / (L : ℤ)
  have hi₀_div : (L : ℤ) * q + z i₀ % (L : ℤ) = z i₀ :=
    Int.mul_ediv_add_emod (z i₀) (L : ℤ)
  have hi₀_mod := hmod_bounds i₀
  have hwrap_last := hinv.wrap iLast i₀
  have hq_comm : (L : ℤ) * q = q * (L : ℤ) := mul_comm _ _
  have hq1_eq : (q + 1) * (L : ℤ) = q * (L : ℤ) + (L : ℤ) := by ring
  have hrange : ∀ i : Fin N,
      q * (L : ℤ) + (s : ℤ) ≤ z i ∧ z i < (q + 1) * (L : ℤ) + (s : ℤ) + (N : ℤ) := by
    intro i
    have hi_last : i.val ≤ iLast.val := by dsimp [iLast]; have := i.isLt; omega
    have h1 : z i₀ ≤ z i := hinv.strictMono.monotone (Fin.le_def.mpr (Nat.zero_le i.val))
    have h2 : z i ≤ z iLast := hinv.strictMono.monotone (Fin.le_def.mpr hi_last)
    omega
  have hintervals : ∀ i : Fin N,
      (q * (L : ℤ) + (s : ℤ) ≤ z i ∧ z i ≤ q * (L : ℤ) + (s : ℤ) + (N : ℤ) - 1) ∨
      ((q + 1) * (L : ℤ) + (s : ℤ) ≤ z i ∧
        z i ≤ (q + 1) * (L : ℤ) + (s : ℤ) + (N : ℤ) - 1) := by
    intro i
    set qi : ℤ := z i / (L : ℤ)
    have hqi_div : (L : ℤ) * qi + z i % (L : ℤ) = z i :=
      Int.mul_ediv_add_emod (z i) (L : ℤ)
    have hqi_mod := hmod_bounds i
    have hri := hrange i
    have hqi_ge : q ≤ qi := by
      by_contra! hlt
      have hle1 : qi ≤ q - 1 := by omega
      have hmul : (L : ℤ) * qi ≤ (L : ℤ) * (q - 1) :=
        mul_le_mul_of_nonneg_left hle1 (by omega)
      have hqm : (L : ℤ) * (q - 1) = q * (L : ℤ) - (L : ℤ) := by ring
      omega
    have hqi_le : qi ≤ q + 1 := by
      by_contra! hgt
      have hge2 : q + 2 ≤ qi := by omega
      have hmul : (L : ℤ) * (q + 2) ≤ (L : ℤ) * qi :=
        mul_le_mul_of_nonneg_left hge2 (by omega)
      have hqp : (L : ℤ) * (q + 2) = (q + 1) * (L : ℤ) + (L : ℤ) := by ring
      omega
    rcases eq_or_lt_of_le hqi_ge with hqi_eq | hgt
    · rw [← hqi_eq] at hqi_div
      exact Or.inl ⟨by omega, by omega⟩
    · have hqi_eq : qi = q + 1 := by omega
      rw [hqi_eq] at hqi_div
      have hqi_comm : (L : ℤ) * (q + 1) = (q + 1) * (L : ℤ) := mul_comm _ _
      exact Or.inr ⟨by omega, by omega⟩
  set B : ℤ := (q + 1) * (L : ℤ) + (s : ℤ)
  let S₁ : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ z i < B)
  set k : ℕ := S₁.card
  have hkN : k ≤ N :=
    (Finset.card_filter_le Finset.univ _).trans_eq (by simp)
  have hlt_B : ∀ i : Fin N, i.val < k → z i < B := by
    intro i hik
    by_contra! hge
    have hsub : S₁ ⊆ Finset.univ.filter (fun j : Fin N ↦ j.val < i.val) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ j, ?_⟩
      by_contra! hij
      have hzj : B ≤ z j := hge.trans (hinv.strictMono.monotone (Fin.le_def.mpr hij))
      exact not_lt_of_ge hzj hj.2
    have hle := (Finset.card_le_card hsub).trans_eq (card_filter_lt_val i.val i.isLt.le)
    omega
  have hge_B : ∀ i : Fin N, k ≤ i.val → B ≤ z i := by
    intro i hki
    by_contra! hlt
    have hsub : Finset.univ.filter (fun j : Fin N ↦ j.val < i.val + 1) ⊆ S₁ := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ j, ?_⟩
      have hji : j ≤ i := Fin.le_def.mpr (by omega)
      exact lt_of_le_of_lt (hinv.strictMono.monotone hji) hlt
    have hle := (card_filter_lt_val (i.val + 1) i.isLt).symm.trans_le
      (Finset.card_le_card hsub)
    omega
  have hdisp₁ : ∀ i : Fin N, i.val < k →
      q * (L : ℤ) + (s : ℤ) ≤ z i - (i.val : ℤ) ∧
        z i - (i.val : ℤ) ≤ q * (L : ℤ) + (s : ℤ) + (N : ℤ) - (k : ℤ) := by
    intro i hik
    have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) hik
    let ik1 : Fin N := ⟨k - 1, by omega⟩
    have hik1_lt : ik1.val < k := by dsimp [ik1]; omega
    have hzi₀ : q * (L : ℤ) + (s : ℤ) ≤ z i₀ := by
      rcases hintervals i₀ with h1 | h2
      · exact h1.1
      · exact False.elim (not_lt_of_ge h2.1 (hlt_B i₀ hk_pos))
    have hzik1 : z ik1 ≤ q * (L : ℤ) + (s : ℤ) + (N : ℤ) - 1 := by
      rcases hintervals ik1 with h1 | h2
      · exact h1.2
      · exact False.elim (not_lt_of_ge h2.1 (hlt_B ik1 hik1_lt))
    have hi_ik1 : i.val ≤ ik1.val := by dsimp [ik1]; omega
    have hsp1 := strictMono_int_spacing hinv.strictMono
      (Fin.le_def.mpr (Nat.zero_le i.val) : i₀ ≤ i)
    have hsp2 := strictMono_int_spacing hinv.strictMono (Fin.le_def.mpr hi_ik1 : i ≤ ik1)
    have hi₀_val : (i₀.val : ℤ) = 0 := by dsimp [i₀]
    have hik1_val : (ik1.val : ℤ) = (k : ℤ) - 1 := by dsimp [ik1]; omega
    rw [hi₀_val] at hsp1
    rw [hik1_val] at hsp2
    omega
  have hdisp₂ : ∀ i : Fin N, k ≤ i.val →
      (q + 1) * (L : ℤ) + (s : ℤ) - (k : ℤ) ≤ z i - (i.val : ℤ) ∧
        z i - (i.val : ℤ) ≤ (q + 1) * (L : ℤ) + (s : ℤ) := by
    intro i hki
    have hk_lt : k < N := Nat.lt_of_le_of_lt hki i.isLt
    let ik : Fin N := ⟨k, hk_lt⟩
    have hzik : (q + 1) * (L : ℤ) + (s : ℤ) ≤ z ik := hge_B ik le_rfl
    have hiLast_val : (iLast.val : ℤ) = (N : ℤ) - 1 := by dsimp [iLast]; omega
    have hiLast_ge : k ≤ iLast.val := by omega
    have hziLast : z iLast ≤ (q + 1) * (L : ℤ) + (s : ℤ) + (N : ℤ) - 1 := by
      rcases hintervals iLast with h1 | h2
      · have hB_eq : B = (q + 1) * (L : ℤ) + (s : ℤ) := rfl
        have hlt1 : z iLast < B := by omega
        exact False.elim (not_le_of_gt hlt1 (hge_B iLast hiLast_ge))
      · exact h2.2
    have hi_last : i.val ≤ iLast.val := by dsimp [iLast]; have := i.isLt; omega
    have hsp1 := strictMono_int_spacing hinv.strictMono (Fin.le_def.mpr hki : ik ≤ i)
    have hsp2 := strictMono_int_spacing hinv.strictMono (Fin.le_def.mpr hi_last : i ≤ iLast)
    have hik_val : (ik.val : ℤ) = (k : ℤ) := by dsimp [ik]
    rw [hik_val] at hsp1
    rw [hiLast_val] at hsp2
    omega
  let F₁ : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ i.val < k)
  let F₂ : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ ¬ (i.val < k))
  have hc₁ : (Finset.univ.filter (fun i : Fin N ↦ i.val < k)).card = k :=
    card_filter_lt_val k hkN
  have hc₂ : (Finset.univ.filter (fun i : Fin N ↦ ¬ (i.val < k))).card = N - k := by
    have hsplit := (Finset.univ : Finset (Fin N)).card_filter_add_card_filter_not
      (fun i : Fin N ↦ i.val < k)
    have huniv : (Finset.univ : Finset (Fin N)).card = N := Finset.card_fin N
    omega
  have hF₁_card : (F₁.card : ℤ) = (k : ℤ) := by exact_mod_cast hc₁
  have hF₂_card : (F₂.card : ℤ) = (N : ℤ) - (k : ℤ) := by
    have hF₂_eq : F₂.card = N - k := hc₂
    omega
  set sumAbs : ℕ := ∑ i : Fin N, Int.natAbs (z i - (i.val : ℤ))
  have hsum_split : (sumAbs : ℤ) =
      (∑ i ∈ F₁, (Int.natAbs (z i - (i.val : ℤ)) : ℤ)) +
      (∑ i ∈ F₂, (Int.natAbs (z i - (i.val : ℤ)) : ℤ)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
      (fun i : Fin N ↦ i.val < k) (fun i : Fin N ↦ (Int.natAbs (z i - (i.val : ℤ)) : ℤ))).symm
    simpa [sumAbs, F₁, F₂] using h1
  suffices h2 : ((N * (L - N) : ℕ) : ℤ) ≤ 2 * (sumAbs : ℤ) by omega
  have hNL_cast : ((N * (L - N) : ℕ) : ℤ) = (N : ℤ) * ((L : ℤ) - (N : ℤ)) := by
    zify [show N ≤ L by omega]
  rw [hNL_cast]
  have hL_cases : (L : ℤ) = 2 * (s : ℤ) ∨ (L : ℤ) = 2 * (s : ℤ) + 1 := by omega
  rcases lt_trichotomy q (-1) with hq_neg2 | hq_eq | hq_nonneg
  · have hq_le : q ≤ -2 := by omega
    have hqL1 : (q + 1) * (L : ℤ) ≤ -(L : ℤ) := by
      have h := mul_le_mul_of_nonneg_right (by omega : q + 1 ≤ -1) (by omega : (0 : ℤ) ≤ L)
      linarith
    have hqL2 : q * (L : ℤ) ≤ -2 * (L : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hs₁ := card_mul_le_sum_natAbs F₁ z ((L : ℤ) - (s : ℤ)) fun i hi ↦ by
      have hd := (hdisp₁ i (Finset.mem_filter.mp hi).2).2
      omega
    have hs₂ := card_mul_le_sum_natAbs F₂ z ((L : ℤ) - (s : ℤ)) fun i hi ↦ by
      have hd := (hdisp₂ i (Nat.le_of_not_lt (Finset.mem_filter.mp hi).2)).2
      omega
    rw [hF₁_card] at hs₁
    rw [hF₂_card] at hs₂
    have htot_eq : (N : ℤ) * ((L : ℤ) - (s : ℤ)) =
        (k : ℤ) * ((L : ℤ) - (s : ℤ)) + ((N : ℤ) - (k : ℤ)) * ((L : ℤ) - (s : ℤ)) := by ring
    have htot : (N : ℤ) * ((L : ℤ) - (s : ℤ)) ≤ (sumAbs : ℤ) := by
      rw [htot_eq, hsum_split]
      exact add_le_add hs₁ hs₂
    exact endpoint_arith_neg2 (by omega) (by omega) htot
  · have hs₁ := card_mul_le_sum_natAbs F₁ z ((L : ℤ) - (s : ℤ) - (N : ℤ) + (k : ℤ))
      fun i hi ↦ by
        have hd := (hdisp₁ i (Finset.mem_filter.mp hi).2).2
        rw [hq_eq] at hd
        omega
    have hs₂ := card_mul_le_sum_natAbs F₂ z ((s : ℤ) - (k : ℤ)) fun i hi ↦ by
      have hd := (hdisp₂ i (Nat.le_of_not_lt (Finset.mem_filter.mp hi).2)).1
      rw [hq_eq] at hd
      omega
    rw [hF₁_card] at hs₁
    rw [hF₂_card] at hs₂
    have htot : (k : ℤ) * ((L : ℤ) - (s : ℤ) - (N : ℤ) + (k : ℤ)) +
        ((N : ℤ) - (k : ℤ)) * ((s : ℤ) - (k : ℤ)) ≤ (sumAbs : ℤ) := by
      rw [hsum_split]
      exact add_le_add hs₁ hs₂
    exact endpoint_arith_neg1 hL_cases htot
  · have hq0 : 0 ≤ q := by omega
    have hqL0 : 0 ≤ q * (L : ℤ) := mul_nonneg hq0 (by omega)
    have hqL1 : (L : ℤ) ≤ (q + 1) * (L : ℤ) := le_mul_of_one_le_left (by omega) (by omega)
    have hs₁ := card_mul_le_sum_natAbs F₁ z (s : ℤ) fun i hi ↦ by
      have hd := (hdisp₁ i (Finset.mem_filter.mp hi).2).1
      omega
    have hs₂ := card_mul_le_sum_natAbs F₂ z ((L : ℤ) + (s : ℤ) - (k : ℤ)) fun i hi ↦ by
      have hd := (hdisp₂ i (Nat.le_of_not_lt (Finset.mem_filter.mp hi).2)).1
      omega
    rw [hF₁_card] at hs₁
    rw [hF₂_card] at hs₂
    have htot : (k : ℤ) * (s : ℤ) + ((N : ℤ) - (k : ℤ)) * ((L : ℤ) + (s : ℤ) - (k : ℤ)) ≤
        (sumAbs : ℤ) := by
      rw [hsum_split]
      exact add_le_add hs₁ hs₂
    exact endpoint_arith_nonneg (by omega) (by omega) (by omega) hL_cases htot

private lemma le_ssepPeriodicGraph_diam_of_two_mul_le {N L : ℕ} (h2NL : 2 * N ≤ L) :
    (N * (L - N) + 1) / 2 ≤ (ssepPeriodicGraph N L).diam := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hNL : N ≤ L := by omega
    have hL : 0 < L := by omega
    have : Nonempty (SsepConfig N L) := ⟨ssepLeftPacked N L hNL⟩
    set s : ℕ := L / 2
    have hsNL : s + N ≤ L := by omega
    let x := ssepLeftPacked N L hNL
    let y : SsepConfig N L :=
      { sites := (Finset.range N).attach.image
          (fun i ↦ ⟨s + i.1, by have := Finset.mem_range.mp i.2; omega⟩)
        card_eq := by
          rw [Finset.card_image_of_injective]
          · simp
          · intro a b hab
            exact Subtype.ext (by have := Fin.mk.inj hab; omega) }
    have hy_mem : ∀ j : Fin L, j ∈ y.sites ↔ s ≤ j.val ∧ j.val < s + N := by
      intro j
      simp only [y, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_range, Fin.ext_iff]
      constructor
      · rintro ⟨a, _, haj⟩
        omega
      · intro hj
        exact ⟨j.val - s, by omega, by omega⟩
    let z₀ : Fin N → ℤ := fun i ↦ (i.val : ℤ)
    have hinv₀ : PeriodicLiftInv N L hL x z₀ := by
      refine ⟨fun a b hab ↦ Int.ofNat_lt.mpr hab, fun a b ↦ ?_, fun i ↦ ?_⟩
      · have ha := a.isLt
        have hb := b.isLt
        dsimp [z₀]
        omega
      · rw [mem_ssepLeftPacked_iff]
        rw [← Int.ofNat_lt, projSite_val L hL (i.val : ℤ),
          Int.emod_eq_of_lt (by omega) (by omega)]
        exact Int.ofNat_lt.mpr i.isLt
    have hconn := ssepPeriodicGraph_connected hNL
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist x y
    obtain ⟨z, hinv, hcost⟩ := periodic_lift_walk w hinv₀
    have hzero : ∑ i : Fin N, Int.natAbs (z₀ i - (i.val : ℤ)) = 0 := by
      simp [z₀]
    rw [hzero, zero_add] at hcost
    have hlow := periodic_endpoint_cost hN h2NL hy_mem hinv
    have hne : (ssepPeriodicGraph N L).ediam ≠ ⊤ :=
      (ssepPeriodicGraph N L).connected_iff_ediam_ne_top.mp hconn
    exact (hlow.trans hcost).trans (hw ▸ (ssepPeriodicGraph N L).dist_le_diam hne)

/-- Lower bound `(N * (L - N) + 1) / 2 ≤ diam` for the periodic SSEP transition graph when
`N ≤ L`. -/
theorem le_ssepPeriodicGraph_diam {N L : ℕ} (hNL : N ≤ L) :
    (N * (L - N) + 1) / 2 ≤ (ssepPeriodicGraph N L).diam := by
  by_cases h2NL : 2 * N ≤ L
  · exact le_ssepPeriodicGraph_diam_of_two_mul_le h2NL
  · have h2NL' : 2 * (L - N) ≤ L := by omega
    have hlow := le_ssepPeriodicGraph_diam_of_two_mul_le h2NL'
    have hiso := iso_diam_eq (ssepPeriodicComplIso N L hNL)
    have hmul : (L - N) * (L - (L - N)) = N * (L - N) := by
      rw [Nat.sub_sub_self hNL, mul_comm]
    rw [hiso, hmul] at hlow
    exact hlow

/-- Connectivity and exact diameter `(N * (L - N) + 1) / 2` of the periodic SSEP transition graph
for `N ≤ L`. -/
theorem ssepPeriodicGraph_diam {N L : ℕ} (hNL : N ≤ L) :
    (ssepPeriodicGraph N L).Connected ∧
      (ssepPeriodicGraph N L).diam = (N * (L - N) + 1) / 2 :=
  ⟨ssepPeriodicGraph_connected hNL,
    le_antisymm (ssepPeriodicGraph_diam_le_half hNL).2 (le_ssepPeriodicGraph_diam hNL)⟩

/-! ### 4. Main Theorem 1, Remark 1 constructive walk, and Table 1 verification -/

/-- Exact diameters of the hard-wall and periodic SSEP transition graphs for `N ≤ L`. -/
theorem ssep_diameters {N L : ℕ} (hNL : N ≤ L) :
    (ssepHardWallGraph N L).diam = N * (L - N) ∧
      (ssepPeriodicGraph N L).diam = (N * (L - N) + 1) / 2 :=
  ⟨(ssepHardWallGraph_diam hNL).2, (ssepPeriodicGraph_diam hNL).2⟩

/-- Exact diameters of the hard-wall and periodic SSEP transition graphs for `N ≤ L`, expressing
the periodic SSEP diameter as `Nat.ceil (((N * (L - N) : ℕ) : ℚ) / 2)`. -/
theorem ssep_diameters_ceil {N L : ℕ} (hNL : N ≤ L) :
    (ssepHardWallGraph N L).diam = N * (L - N) ∧
      (ssepPeriodicGraph N L).diam = Nat.ceil (((N * (L - N) : ℕ) : ℚ) / 2) := by
  refine ⟨(ssepHardWallGraph_diam hNL).2, ?_⟩
  rw [(ssepPeriodicGraph_diam hNL).2]
  apply eq_of_forall_ge_iff
  intro c
  rw [Nat.ceil_le, div_le_iff₀ (by norm_num)]
  have hcast : ((N * (L - N) : ℕ) : ℚ) ≤ (c : ℚ) * 2 ↔ N * (L - N) ≤ 2 * c := by
    exact_mod_cast (by omega : N * (L - N) ≤ c * 2 ↔ N * (L - N) ≤ 2 * c)
  rw [hcast]
  omega

private lemma hardWallAdj_insert_erase {N L : ℕ} (S₀ : Finset (Fin L))
    (hS₀ : S₀.card = N) {a a' : Fin L} (ha : a ∉ S₀) (ha' : a' ∉ S₀)
    (hadj : hardWallSiteAdj L a a') :
    (ssepHardWallGraph (N + 1) L).Adj
      ⟨insert a S₀, by rw [Finset.card_insert_of_notMem ha, hS₀]⟩
      ⟨insert a' S₀, by rw [Finset.card_insert_of_notMem ha', hS₀]⟩ := by
  have hne : a ≠ a' := by
    rcases hadj with h | h <;> exact Fin.ext_iff.mp.mt (by omega)
  refine ⟨a, a', hadj, Finset.mem_insert_self a S₀, ?_, ?_⟩
  · rw [Finset.mem_insert]
    push Not
    exact ⟨hne.symm, ha'⟩
  · ext s
    by_cases hsa : s = a
    · subst hsa
      simp [ha, hne]
    · by_cases hsa' : s = a'
      · subst hsa'
        simp [ha', hne.symm]
      · simp [hsa, hsa']

private def singleParticleHardWallWalk {N L : ℕ} (S₀ : Finset (Fin L)) (hS₀ : S₀.card = N) :
    ∀ (d : ℕ) (a b : Fin L), Nat.dist a.val b.val = d →
      (∀ s : Fin L, min a b ≤ s → s ≤ max a b → s ∉ S₀) →
      ∀ (ha : a ∉ S₀) (hb : b ∉ S₀),
      {w : (ssepHardWallGraph (N + 1) L).Walk
        ⟨insert a S₀, by rw [Finset.card_insert_of_notMem ha, hS₀]⟩
        ⟨insert b S₀, by rw [Finset.card_insert_of_notMem hb, hS₀]⟩ //
        w.length = d ∧ ∀ q ∈ w.support, ∃ s : Fin L,
          min a b ≤ s ∧ s ≤ max a b ∧ q.sites = insert s S₀}
  | 0, a, b, hd, _, ha, hb =>
    ⟨walkCast rfl (by
      have hab : a = b := Fin.ext (Nat.eq_of_dist_eq_zero hd)
      subst hab
      rfl) SimpleGraph.Walk.nil,
      ⟨by simp, fun q hq ↦ by
        have hab : a = b := Fin.ext (Nat.eq_of_dist_eq_zero hd)
        subst hab
        rw [support_walkCast, SimpleGraph.Walk.support_nil, List.mem_singleton] at hq
        subst hq
        exact ⟨a, min_le_left a a, le_max_left a a, rfl⟩⟩⟩
  | d + 1, a, b, hd, hfree, ha, hb =>
    let a' : Fin L :=
      if h : a.val < b.val then ⟨a.val + 1, by omega⟩ else ⟨a.val - 1, by omega⟩
    have hne : a.val ≠ b.val := by
      intro heq
      rw [heq, Nat.dist_self] at hd
      exact Nat.succ_ne_zero d hd.symm
    have ha'_mem : min a b ≤ a' ∧ a' ≤ max a b := by
      by_cases hab : a.val < b.val
      · have ha'_eq : a' = ⟨a.val + 1, by omega⟩ := dite_eq_left hab
        have hab' : a ≤ b := Fin.mk_le_mk.mpr hab.le
        rw [ha'_eq, min_eq_left hab', max_eq_right hab']
        exact ⟨Fin.mk_le_mk.mpr (by omega), Fin.mk_le_mk.mpr (by omega)⟩
      · have ha'_eq : a' = ⟨a.val - 1, by omega⟩ := dite_eq_right hab
        have hba : b ≤ a := Fin.mk_le_mk.mpr (by omega)
        rw [ha'_eq, min_eq_right hba, max_eq_left hba]
        exact ⟨Fin.mk_le_mk.mpr (by omega), Fin.mk_le_mk.mpr (by omega)⟩
    have ha' : a' ∉ S₀ := hfree a' ha'_mem.1 ha'_mem.2
    have hadj : hardWallSiteAdj L a a' := by
      dsimp [a']
      by_cases hab : a.val < b.val
      · rw [dite_eq_left hab]
        exact Or.inl rfl
      · rw [dite_eq_right hab]
        exact Or.inr (by dsimp; omega)
    have hstep := hardWallAdj_insert_erase S₀ hS₀ ha ha' hadj
    have hd' : Nat.dist a'.val b.val = d := by
      rw [Nat.dist_eq_max_sub_min] at hd ⊢
      dsimp [a']
      by_cases hab : a.val < b.val
      · rw [dite_eq_left hab]
        dsimp
        omega
      · rw [dite_eq_right hab]
        dsimp
        omega
    have hmin : min a b ≤ min a' b := le_min ha'_mem.1 (min_le_right a b)
    have hmax : max a' b ≤ max a b := max_le ha'_mem.2 (le_max_right a b)
    have hfree' : ∀ s : Fin L, min a' b ≤ s → s ≤ max a' b → s ∉ S₀ :=
      fun s hs1 hs2 ↦ hfree s (hmin.trans hs1) (hs2.trans hmax)
    let rest := singleParticleHardWallWalk S₀ hS₀ d a' b hd' hfree' ha' hb
    ⟨SimpleGraph.Walk.cons hstep rest.1,
      ⟨by simp [rest.2.1], fun q hq ↦ by
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hq
        rcases hq with rfl | hq'
        · exact ⟨a, min_le_left a b, le_max_left a b, rfl⟩
        · obtain ⟨s, hs1, hs2, hqs⟩ := rest.2.2 q hq'
          exact ⟨s, hmin.trans hs1, hs2.trans hmax, hqs⟩⟩⟩

private def liftHardWallWalkInsert {N L : ℕ} (p₀ : Fin L) :
    ∀ {a b : SsepConfig N L} (w : (ssepHardWallGraph N L).Walk a b)
      (ha : p₀ ∉ a.sites) (hb : p₀ ∉ b.sites),
      (∀ q ∈ w.support, p₀ ∉ q.sites) →
      {w' : (ssepHardWallGraph (N + 1) L).Walk
        ⟨insert p₀ a.sites, by rw [Finset.card_insert_of_notMem ha, a.card_eq]⟩
        ⟨insert p₀ b.sites, by rw [Finset.card_insert_of_notMem hb, b.card_eq]⟩ //
        w'.length = w.length ∧ ∀ q' ∈ w'.support, ∃ q ∈ w.support, q'.sites = insert p₀ q.sites}
  | a, _, SimpleGraph.Walk.nil, _, _, _ =>
    ⟨SimpleGraph.Walk.nil, ⟨rfl, fun q' hq' ↦ by
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq'
      subst hq'
      exact ⟨a, SimpleGraph.Walk.start_mem_support _, rfl⟩⟩⟩
  | a, b, @SimpleGraph.Walk.cons _ _ _ c _ hadj w_tail, ha, hb, hw =>
    have hc : p₀ ∉ c.sites :=
      hw c (SimpleGraph.Walk.support_subset_support_cons w_tail hadj
        (SimpleGraph.Walk.start_mem_support w_tail))
    have hwt : ∀ q ∈ w_tail.support, p₀ ∉ q.sites :=
      fun q hq ↦ hw q (SimpleGraph.Walk.support_subset_support_cons w_tail hadj hq)
    let tail' := liftHardWallWalkInsert p₀ w_tail hc hb hwt
    have hstep : (ssepHardWallGraph (N + 1) L).Adj
        ⟨insert p₀ a.sites, by rw [Finset.card_insert_of_notMem ha, a.card_eq]⟩
        ⟨insert p₀ c.sites, by rw [Finset.card_insert_of_notMem hc, c.card_eq]⟩ := by
      rcases hadj with ⟨u, v, huv, hu, hv, hcsites⟩
      have hup : u ≠ p₀ := fun h ↦ ha (h ▸ hu)
      have hvp : v ≠ p₀ := fun h ↦ hc (hcsites ▸ h ▸ Finset.mem_insert_self v _)
      refine ⟨u, v, huv, Finset.mem_insert_of_mem hu, ?_, ?_⟩
      · rw [Finset.mem_insert]
        push Not
        exact ⟨hvp, hv⟩
      · ext s
        change s ∈ insert p₀ c.sites ↔ s ∈ insert v ((insert p₀ a.sites).erase u)
        rw [hcsites]
        by_cases hsp : s = p₀
        · subst hsp
          simp [hup.symm, hvp.symm]
        · simp [hsp]
    ⟨SimpleGraph.Walk.cons hstep tail'.1,
      ⟨by simp [tail'.2.1], fun q' hq' ↦ by
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hq'
        rcases hq' with rfl | hq''
        · exact ⟨a, SimpleGraph.Walk.start_mem_support _, rfl⟩
        · obtain ⟨q, hq_mem, hqs⟩ := tail'.2.2 q' hq''
          exact ⟨q, SimpleGraph.Walk.support_subset_support_cons w_tail hadj hq_mem, hqs⟩⟩⟩

private lemma pos_erase_eq_succAbove {N L : ℕ} (x : SsepConfig (N + 1) L)
    (i₀ : Fin (N + 1)) (hcard : (x.sites.erase (x.pos i₀)).card = N) :
    (⟨x.sites.erase (x.pos i₀), hcard⟩ : SsepConfig N L).pos =
      OrderEmbedding.ofStrictMono (fun j ↦ x.pos (i₀.succAbove j))
        (x.strictMono_pos.comp (Fin.strictMono_succAbove i₀)) := by
  symm
  apply Finset.orderEmbOfFin_unique' hcard
  intro j
  change x.pos (i₀.succAbove j) ∈ x.sites.erase (x.pos i₀)
  rw [Finset.mem_erase]
  exact ⟨x.pos.injective.ne (Fin.succAbove_ne i₀ j), x.pos_mem _⟩

private def hardWallWitnessWalk :
    ∀ {N L : ℕ} (x y : SsepConfig N L),
      {w : (ssepHardWallGraph N L).Walk x y //
        w.length ≤ ∑ i : Fin N, Nat.dist (x.pos i).val (y.pos i).val ∧
        ∀ q ∈ w.support, ∀ s ∈ q.sites,
          ∃ i : Fin N, min (x.pos i) (y.pos i) ≤ s ∧ s ≤ max (x.pos i) (y.pos i)}
  | 0, L, x, y =>
    have hxy : x = y := by
      ext s
      have hx : x.sites = ∅ := Finset.card_eq_zero.mp x.card_eq
      have hy : y.sites = ∅ := Finset.card_eq_zero.mp y.card_eq
      simp [hx, hy]
    ⟨walkCast rfl hxy SimpleGraph.Walk.nil,
      ⟨by simp, fun q hq s hs ↦ by
        subst hxy
        rw [support_walkCast, SimpleGraph.Walk.support_nil, List.mem_singleton] at hq
        subst hq
        have hq0 : q.sites = ∅ := Finset.card_eq_zero.mp q.card_eq
        rw [hq0] at hs
        exact False.elim (Finset.notMem_empty s hs)⟩⟩
  | N + 1, L, x, y =>
    let flexSet : Finset (Fin (N + 1)) :=
      Finset.univ.filter (fun i₀ : Fin (N + 1) ↦ ∀ j : Fin (N + 1), j ≠ i₀ →
        ¬ (min (x.pos i₀) (y.pos i₀) ≤ x.pos j ∧ x.pos j ≤ max (x.pos i₀) (y.pos i₀)))
    have hflex_ne : flexSet.Nonempty := by
      obtain ⟨i₀, hi₀⟩ := exists_flexible_particle x y
      exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    let i₀ : Fin (N + 1) := flexSet.min' hflex_ne
    have hflex : ∀ j : Fin (N + 1), j ≠ i₀ →
        ¬ (min (x.pos i₀) (y.pos i₀) ≤ x.pos j ∧ x.pos j ≤ max (x.pos i₀) (y.pos i₀)) :=
      (Finset.mem_filter.mp (Finset.min'_mem flexSet hflex_ne)).2
    let S₀ : Finset (Fin L) := x.sites.erase (x.pos i₀)
    have hS₀ : S₀.card = N := by
      rw [Finset.card_erase_of_mem (x.pos_mem i₀), x.card_eq]
      exact Nat.add_sub_cancel N 1
    have ha : x.pos i₀ ∉ S₀ := Finset.notMem_erase _ _
    have hfree : ∀ s : Fin L,
        min (x.pos i₀) (y.pos i₀) ≤ s → s ≤ max (x.pos i₀) (y.pos i₀) → s ∉ S₀ := by
      intro s hs1 hs2 hsS
      rw [Finset.mem_erase] at hsS
      have hsx : s ∈ (x.sites : Set (Fin L)) := hsS.2
      rw [← x.range_pos, Set.mem_range] at hsx
      obtain ⟨j, rfl⟩ := hsx
      exact hflex j (fun hij ↦ hsS.1 (congrArg x.pos hij)) ⟨hs1, hs2⟩
    have hb : y.pos i₀ ∉ S₀ :=
      hfree (y.pos i₀) (min_le_right _ _) (le_max_right _ _)
    let w₁ := singleParticleHardWallWalk S₀ hS₀
      (Nat.dist (x.pos i₀).val (y.pos i₀).val) (x.pos i₀) (y.pos i₀) rfl hfree ha hb
    have hx_eq : (⟨insert (x.pos i₀) S₀, by
        rw [Finset.card_insert_of_notMem ha, hS₀]⟩ : SsepConfig (N + 1) L) = x :=
      SsepConfig.ext (Finset.insert_erase (x.pos_mem i₀))
    let x' : SsepConfig (N + 1) L :=
      ⟨insert (y.pos i₀) S₀, by rw [Finset.card_insert_of_notMem hb, hS₀]⟩
    let x_sub : SsepConfig N L := ⟨S₀, hS₀⟩
    have hy_sub_card : (y.sites.erase (y.pos i₀)).card = N := by
      rw [Finset.card_erase_of_mem (y.pos_mem i₀), y.card_eq]
      exact Nat.add_sub_cancel N 1
    let y_sub : SsepConfig N L := ⟨y.sites.erase (y.pos i₀), hy_sub_card⟩
    let w₂ := hardWallWitnessWalk x_sub y_sub
    have hx_pos : x_sub.pos =
        OrderEmbedding.ofStrictMono (fun j ↦ x.pos (i₀.succAbove j))
          (x.strictMono_pos.comp (Fin.strictMono_succAbove i₀)) :=
      pos_erase_eq_succAbove x i₀ hS₀
    have hy_pos : y_sub.pos =
        OrderEmbedding.ofStrictMono (fun j ↦ y.pos (i₀.succAbove j))
          (y.strictMono_pos.comp (Fin.strictMono_succAbove i₀)) :=
      pos_erase_eq_succAbove y i₀ hy_sub_card
    have hw₂_env : ∀ q ∈ w₂.1.support, ∀ s ∈ q.sites, ∃ j : Fin N,
        min (x.pos (i₀.succAbove j)) (y.pos (i₀.succAbove j)) ≤ s ∧
        s ≤ max (x.pos (i₀.succAbove j)) (y.pos (i₀.succAbove j)) := by
      intro q hq s hs
      obtain ⟨j, hj1, hj2⟩ := w₂.2.2 q hq s hs
      rw [hx_pos, hy_pos] at hj1 hj2
      exact ⟨j, hj1, hj2⟩
    have hw₂_avoid : ∀ q ∈ w₂.1.support, y.pos i₀ ∉ q.sites := by
      intro q hq hy0
      obtain ⟨j, hj1, hj2⟩ := hw₂_env q hq (y.pos i₀) hy0
      set k : Fin (N + 1) := i₀.succAbove j
      have hki : k ≠ i₀ := Fin.succAbove_ne i₀ j
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · have hyk : y.pos k < y.pos i₀ := y.strictMono_pos hlt
        have hxk : x.pos k < x.pos i₀ := x.strictMono_pos hlt
        have hyx : y.pos i₀ ≤ x.pos k := by
          rcases le_max_iff.mp hj2 with h | h
          · exact h
          · exact False.elim (not_lt_of_ge h hyk)
        exact hflex k hki ⟨(min_le_right _ _).trans hyx, hxk.le.trans (le_max_left _ _)⟩
      · have hyk : y.pos i₀ < y.pos k := y.strictMono_pos hgt
        have hxk : x.pos i₀ < x.pos k := x.strictMono_pos hgt
        have hxy_k : x.pos k ≤ y.pos i₀ := by
          rcases min_le_iff.mp hj1 with h | h
          · exact h
          · exact False.elim (not_lt_of_ge h hyk)
        exact hflex k hki ⟨(min_le_left _ _).trans hxk.le, hxy_k.trans (le_max_right _ _)⟩
    have hb_sub : y.pos i₀ ∉ y_sub.sites := Finset.notMem_erase _ _
    let w₂' := liftHardWallWalkInsert (y.pos i₀) w₂.1 hb hb_sub hw₂_avoid
    have hy_eq : (⟨insert (y.pos i₀) y_sub.sites, by
        rw [Finset.card_insert_of_notMem hb_sub, y_sub.card_eq]⟩ : SsepConfig (N + 1) L) = y :=
      SsepConfig.ext (Finset.insert_erase (y.pos_mem i₀))
    let w₁' : (ssepHardWallGraph (N + 1) L).Walk x x' := walkCast hx_eq rfl w₁.1
    let w₂'' : (ssepHardWallGraph (N + 1) L).Walk x' y := walkCast rfl hy_eq w₂'.1
    ⟨w₁'.append w₂'',
      by
        rw [SimpleGraph.Walk.length_append, length_walkCast, length_walkCast]
        have hsum : ∑ i : Fin (N + 1), Nat.dist (x.pos i).val (y.pos i).val =
            Nat.dist (x.pos i₀).val (y.pos i₀).val +
            ∑ j : Fin N, Nat.dist (x_sub.pos j).val (y_sub.pos j).val := by
          rw [Fin.sum_univ_succAbove _ i₀, hx_pos, hy_pos]
          rfl
        have hw₁len := w₁.2.1
        have hw₂'len := w₂'.2.1
        have hw₂len := w₂.2.1
        omega,
      fun q hq s hs ↦ by
        rw [SimpleGraph.Walk.support_append, support_walkCast, support_walkCast] at hq
        rcases List.mem_append.mp hq with hq₁ | hq₂
        · obtain ⟨t, ht1, ht2, hqt⟩ := w₁.2.2 q hq₁
          rw [hqt, Finset.mem_insert] at hs
          rcases hs with rfl | hsS
          · exact ⟨i₀, ht1, ht2⟩
          · have hsx : s ∈ (x.sites : Set (Fin L)) := (Finset.mem_erase.mp hsS).2
            rw [← x.range_pos, Set.mem_range] at hsx
            obtain ⟨j, rfl⟩ := hsx
            exact ⟨j, min_le_left _ _, le_max_left _ _⟩
        · obtain ⟨q_sub, hq_sub, hqs⟩ := w₂'.2.2 q (List.mem_of_mem_tail hq₂)
          rw [hqs, Finset.mem_insert] at hs
          rcases hs with rfl | hs_sub
          · exact ⟨i₀, min_le_right _ _, le_max_right _ _⟩
          · obtain ⟨j, hj1, hj2⟩ := hw₂_env q_sub hq_sub s hs_sub
            exact ⟨i₀.succAbove j, hj1, hj2⟩⟩

private def arcEmbedSite {L : ℕ} (c : Fin L) (len : ℕ) (j : Fin len) : Fin L :=
  ⟨(c.val + j.val) % L, Nat.mod_lt _ c.pos⟩

private lemma arcEmbedSite_inj {L : ℕ} (c : Fin L) {len : ℕ} (hlen : len ≤ L) :
    Function.Injective (arcEmbedSite c len) := by
  intro j₁ j₂ hj
  have hL : 0 < L := c.pos
  have hc : c.val < L := c.isLt
  have hj₁ : j₁.val < L := lt_of_lt_of_le j₁.isLt hlen
  have hj₂ : j₂.val < L := lt_of_lt_of_le j₂.isLt hlen
  have hjv : (c.val + j₁.val) % L = (c.val + j₂.val) % L := Fin.ext_iff.mp hj
  have h1 : (c.val + j₁.val + (L - c.val)) % L = (c.val + j₂.val + (L - c.val)) % L := by
    rw [Nat.add_mod, hjv, ← Nat.add_mod]
  have e1 : c.val + j₁.val + (L - c.val) = j₁.val + L := by omega
  have e2 : c.val + j₂.val + (L - c.val) = j₂.val + L := by omega
  rw [e1, e2, Nat.add_mod_right, Nat.add_mod_right,
    Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at h1
  exact Fin.ext h1

private lemma arcEmbedSite_mem {L : ℕ} (c : Fin L) (len : ℕ) (j : Fin len) :
    arcEmbedSite c len j ∈ periodicArc L c len :=
  mem_periodicArc.mpr ⟨j.val, j.isLt, rfl⟩

private lemma mem_periodicArc_iff_arcEmbedSite {L : ℕ} (c : Fin L) (len : ℕ) (s : Fin L) :
    s ∈ periodicArc L c len ↔ ∃ j : Fin len, arcEmbedSite c len j = s := by
  rw [mem_periodicArc, Fin.exists_iff]
  exact ⟨fun ⟨j, hj, hjs⟩ ↦ ⟨j, hj, Fin.ext hjs⟩,
    fun ⟨j, hj, hjs⟩ ↦ ⟨j, hj, Fin.ext_iff.mp hjs⟩⟩

private def liftArcConfigCfg {N L K len : ℕ} (c : Fin L) (hlen : len ≤ L)
    (F : Finset (Fin L)) (hF : Disjoint F (periodicArc L c len))
    (hcard : K + F.card = N) (q : SsepConfig K len) : SsepConfig N L where
  sites := q.sites.image (arcEmbedSite c len) ∪ F
  card_eq := by
    have hdisj : Disjoint (q.sites.image (arcEmbedSite c len)) F := by
      rw [Finset.disjoint_left]
      intro s hs hsF
      rcases Finset.mem_image.mp hs with ⟨j, _, rfl⟩
      exact Finset.disjoint_left.mp hF hsF (arcEmbedSite_mem c len j)
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (arcEmbedSite_inj c hlen), q.card_eq, hcard]

private def liftArcGraphHom {N L K len : ℕ} (c : Fin L) (hlen : len ≤ L)
    (F : Finset (Fin L)) (hF : Disjoint F (periodicArc L c len))
    (hcard : K + F.card = N) :
    ssepHardWallGraph K len →g ssepPeriodicGraph N L where
  toFun := liftArcConfigCfg c hlen F hF hcard
  map_rel' := by
    rintro q₁ q₂ ⟨u, v, huv, hu, hv, hq₂⟩
    let u' : Fin L := arcEmbedSite c len u
    let v' : Fin L := arcEmbedSite c len v
    have hinj := arcEmbedSite_inj c hlen
    have hu'F : u' ∉ F :=
      Finset.disjoint_right.mp hF (arcEmbedSite_mem c len u)
    have hv'F : v' ∉ F :=
      Finset.disjoint_right.mp hF (arcEmbedSite_mem c len v)
    have hadj_per : periodicSiteAdj L u' v' := by
      rcases huv with huv | hvu
      · refine Or.inl ?_
        dsimp [u', v', arcEmbedSite]
        rw [Nat.mod_add_mod, Nat.add_assoc, huv]
      · refine Or.inr ?_
        dsimp [u', v', arcEmbedSite]
        rw [Nat.mod_add_mod, Nat.add_assoc, hvu]
    refine ⟨u', v', hadj_per, Finset.mem_union_left F (Finset.mem_image_of_mem _ hu), ?_, ?_⟩
    · change v' ∉ q₁.sites.image (arcEmbedSite c len) ∪ F
      rw [Finset.mem_union, Finset.mem_image]
      push Not
      exact ⟨fun w hw heq ↦ hv (hinj heq ▸ hw), hv'F⟩
    · dsimp [liftArcConfigCfg]
      rw [hq₂, Finset.image_insert, Finset.image_erase hinj,
        Finset.erase_union_distrib, Finset.erase_eq_of_notMem hu'F,
        Finset.insert_union]

private def restrictArcConfigCfg {N L K len : ℕ} (c : Fin L) (hlen : len ≤ L)
    (z : SsepConfig N L) (hz : (z.sites ∩ periodicArc L c len).card = K) :
    SsepConfig K len where
  sites := (Finset.univ : Finset (Fin len)).filter (fun j ↦ arcEmbedSite c len j ∈ z.sites)
  card_eq := by
    have himg : ((Finset.univ : Finset (Fin len)).filter
        (fun j ↦ arcEmbedSite c len j ∈ z.sites)).image (arcEmbedSite c len) =
        z.sites ∩ periodicArc L c len := by
      ext s
      rw [Finset.mem_image, Finset.mem_inter, mem_periodicArc_iff_arcEmbedSite]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨(Finset.mem_filter.mp hj).2, j, rfl⟩
      · rintro ⟨hsz, j, rfl⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsz⟩, rfl⟩
    rw [← hz, ← himg, Finset.card_image_of_injective _ (arcEmbedSite_inj c hlen)]

private lemma liftArcConfigCfg_restrictArcConfigCfg {N L K len : ℕ} (c : Fin L) (hlen : len ≤ L)
    (F : Finset (Fin L)) (hF : Disjoint F (periodicArc L c len))
    (hcard : K + F.card = N) (z : SsepConfig N L)
    (hz : (z.sites ∩ periodicArc L c len).card = K) (hzF : z.sites \ periodicArc L c len = F) :
    liftArcConfigCfg c hlen F hF hcard (restrictArcConfigCfg c hlen z hz) = z := by
  ext s
  dsimp [liftArcConfigCfg, restrictArcConfigCfg]
  rw [Finset.mem_union, Finset.mem_image, ← hzF, Finset.mem_sdiff]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨hsz, _⟩)
    · exact (Finset.mem_filter.mp hj).2
    · exact hsz
  · intro hsz
    by_cases hsa : s ∈ periodicArc L c len
    · obtain ⟨j, rfl⟩ := (mem_periodicArc_iff_arcEmbedSite c len s).mp hsa
      exact Or.inl ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsz⟩, rfl⟩
    · exact Or.inr ⟨hsz, hsa⟩

private def ssepPeriodicArcWalk {N L K len : ℕ} (c : Fin L) (hlen : len ≤ L)
    {z₁ z₂ : SsepConfig N L}
    (hz₁ : (z₁.sites ∩ periodicArc L c len).card = K)
    (hsdiff : z₁.sites \ periodicArc L c len = z₂.sites \ periodicArc L c len) :
    {w : (ssepPeriodicGraph N L).Walk z₁ z₂ // w.length ≤ K * (len - K)} :=
  let A : Finset (Fin L) := periodicArc L c len
  let F : Finset (Fin L) := z₁.sites \ A
  have hF : Disjoint F A := Finset.sdiff_disjoint
  have hcard1 : K + F.card = N := by
    have h := Finset.card_inter_add_card_sdiff z₁.sites A
    rw [hz₁, z₁.card_eq] at h
    exact h
  have hz₂ : (z₂.sites ∩ A).card = K := by
    have h2 := Finset.card_inter_add_card_sdiff z₂.sites A
    have hsdiff' : z₁.sites \ A = z₂.sites \ A := hsdiff
    dsimp [F] at hcard1
    rw [← hsdiff', z₂.card_eq] at h2
    omega
  let q₁ : SsepConfig K len := restrictArcConfigCfg c hlen z₁ hz₁
  let q₂ : SsepConfig K len := restrictArcConfigCfg c hlen z₂ hz₂
  have hlift₁ : liftArcConfigCfg c hlen F hF hcard1 q₁ = z₁ :=
    liftArcConfigCfg_restrictArcConfigCfg c hlen F hF hcard1 z₁ hz₁ rfl
  have hlift₂ : liftArcConfigCfg c hlen F hF hcard1 q₂ = z₂ :=
    liftArcConfigCfg_restrictArcConfigCfg c hlen F hF hcard1 z₂ hz₂ hsdiff.symm
  let w_hw := hardWallWitnessWalk q₁ q₂
  let w_per := w_hw.1.map (liftArcGraphHom c hlen F hF hcard1)
  have hlen_le : w_per.length ≤ K * (len - K) := by
    rw [SimpleGraph.Walk.length_map]
    have hterm : ∀ i : Fin K, Nat.dist (q₁.pos i).val (q₂.pos i).val ≤ len - K := by
      intro i
      have hx1 : i.val ≤ (q₁.pos i).val := q₁.le_val_pos i
      have hx2 : (q₁.pos i).val + (K - 1 - i.val) ≤ len - 1 := q₁.val_pos_le i
      have hy1 : i.val ≤ (q₂.pos i).val := q₂.le_val_pos i
      have hy2 : (q₂.pos i).val + (K - 1 - i.val) ≤ len - 1 := q₂.val_pos_le i
      have hi : i.val < K := i.isLt
      rw [Nat.dist_eq_max_sub_min]
      omega
    have hsum : ∑ i : Fin K, Nat.dist (q₁.pos i).val (q₂.pos i).val ≤ K * (len - K) := by
      calc
        ∑ i : Fin K, Nat.dist (q₁.pos i).val (q₂.pos i).val
            ≤ ∑ _i : Fin K, (len - K) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = K * (len - K) := by simp
    exact w_hw.2.1.trans hsum
  ⟨walkCast hlift₁ hlift₂ w_per, (length_walkCast hlift₁ hlift₂ w_per).trans_le hlen_le⟩

/-- Constructive witness walk between any two periodic SSEP configurations `x` and `y` of length
at most `(N * (L - N) + 1) / 2` (Remark 1). -/
def ssepPeriodicWitnessWalk {N L : ℕ} (x y : SsepConfig N L) :
    {w : (ssepPeriodicGraph N L).Walk x y // w.length ≤ (N * (L - N) + 1) / 2} :=
  if hL0 : L = 0 then
    have hN0 : N = 0 := Nat.le_zero.mp (hL0 ▸ x.card_le)
    have hxy : x = y := by
      ext s
      exact False.elim (Fin.elim0 (hL0 ▸ s))
    ⟨walkCast rfl hxy SimpleGraph.Walk.nil, by simp [hN0]⟩
  else
    have hL : 0 < L := Nat.pos_of_ne_zero hL0
    let S₁ : Finset (Fin L) :=
      Finset.univ.filter (fun a : Fin L ↦
        (x.sites ∩ periodicArc L a (L / 2 + 1)).card =
          (y.sites ∩ periodicArc L a (L / 2 + 1)).card)
    let am : {p : Fin L × ℕ //
        (p.2 = L / 2 ∨ p.2 = L / 2 + 1) ∧ p.2 ≤ L ∧
          (x.sites ∩ periodicArc L p.1 p.2).card =
            (y.sites ∩ periodicArc L p.1 p.2).card} :=
      if h1 : S₁.Nonempty then
        let a := S₁.min' h1
        have ha := (Finset.mem_filter.mp (Finset.min'_mem S₁ h1)).2
        ⟨(a, L / 2 + 1), Or.inr rfl, by omega, ha⟩
      else
        let S₂ : Finset (Fin L) :=
          Finset.univ.filter (fun a : Fin L ↦
            (x.sites ∩ periodicArc L a (L / 2)).card =
              (y.sites ∩ periodicArc L a (L / 2)).card)
        have h2 : S₂.Nonempty := by
          obtain ⟨a, m, hm, _, hcard⟩ := exists_periodicArc_eq_card hL x y
          rcases hm with rfl | rfl
          · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hcard⟩⟩
          · exact False.elim (h1 ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hcard⟩⟩)
        let a := S₂.min' h2
        have ha := (Finset.mem_filter.mp (Finset.min'_mem S₂ h2)).2
        ⟨(a, L / 2), Or.inl rfl, by omega, ha⟩
    let a : Fin L := am.1.1
    let m : ℕ := am.1.2
    have hm : m = L / 2 ∨ m = L / 2 + 1 := am.2.1
    have hmL : m ≤ L := am.2.2.1
    have hcard : (x.sites ∩ periodicArc L a m).card = (y.sites ∩ periodicArc L a m).card :=
      am.2.2.2
    let A₁ : Finset (Fin L) := periodicArc L a m
    let b : Fin L := ⟨(a.val + m) % L, Nat.mod_lt _ hL⟩
    let A₂ : Finset (Fin L) := periodicArc L b (L - m)
    have hunion : A₁ ∪ A₂ = Finset.univ := by
      rw [← periodicArc_add, Nat.add_sub_of_le hmL, periodicArc_self]
    have hdisj : Disjoint A₁ A₂ := by
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
      have hu := Finset.card_union_add_card_inter A₁ A₂
      rw [hunion, Finset.card_univ, Fintype.card_fin,
        card_periodicArc a hmL, card_periodicArc b (Nat.sub_le L m)] at hu
      omega
    have hsdiff₁ : ∀ S : Finset (Fin L), S \ A₁ = S ∩ A₂ := by
      intro S
      ext s
      rw [Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro ⟨hsS, hsA₁⟩
        have hmem : s ∈ A₁ ∪ A₂ := hunion ▸ Finset.mem_univ s
        exact ⟨hsS, (Finset.mem_union.mp hmem).resolve_left hsA₁⟩
      · rintro ⟨hsS, hsA₂⟩
        exact ⟨hsS, Finset.disjoint_right.mp hdisj hsA₂⟩
    have hsdiff₂ : ∀ S : Finset (Fin L), S \ A₂ = S ∩ A₁ := by
      intro S
      ext s
      rw [Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro ⟨hsS, hsA₂⟩
        have hmem : s ∈ A₁ ∪ A₂ := hunion ▸ Finset.mem_univ s
        exact ⟨hsS, (Finset.mem_union.mp hmem).resolve_right hsA₂⟩
      · rintro ⟨hsS, hsA₁⟩
        exact ⟨hsS, Finset.disjoint_left.mp hdisj hsA₁⟩
    let k : ℕ := (x.sites ∩ A₁).card
    have hxA₂ : (x.sites ∩ A₂).card = N - k := by
      have h := Finset.card_inter_add_card_sdiff x.sites A₁
      rw [hsdiff₁, x.card_eq] at h
      omega
    have hkN : k ≤ N := by
      have h := Finset.card_inter_add_card_sdiff x.sites A₁
      rw [x.card_eq] at h
      omega
    have hdisj_mid : Disjoint (y.sites ∩ A₁) (x.sites ∩ A₂) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    let mid : SsepConfig N L :=
      ⟨(y.sites ∩ A₁) ∪ (x.sites ∩ A₂), by
        rw [Finset.card_union_of_disjoint hdisj_mid, ← hcard, hxA₂, Nat.add_sub_of_le hkN]⟩
    have hmid_sdiff₁ : x.sites \ A₁ = mid.sites \ A₁ := by
      rw [hsdiff₁, hsdiff₁]
      ext s
      simp only [mid, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hsx, hsA₂⟩
        exact ⟨Or.inr ⟨hsx, hsA₂⟩, hsA₂⟩
      · rintro ⟨⟨_, hsA₁⟩ | ⟨hsx, _⟩, hsA₂⟩
        · exact False.elim (Finset.disjoint_left.mp hdisj hsA₁ hsA₂)
        · exact ⟨hsx, hsA₂⟩
    have hmidA₂ : (mid.sites ∩ A₂).card = N - k := by
      rw [← hsdiff₁, ← hmid_sdiff₁, hsdiff₁, hxA₂]
    have hmid_sdiff₂ : mid.sites \ A₂ = y.sites \ A₂ := by
      rw [hsdiff₂, hsdiff₂]
      ext s
      simp only [mid, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨⟨hsy, _⟩ | ⟨_, hsA₂⟩, hsA₁⟩
        · exact ⟨hsy, hsA₁⟩
        · exact False.elim (Finset.disjoint_left.mp hdisj hsA₁ hsA₂)
      · rintro ⟨hsy, hsA₁⟩
        exact ⟨Or.inl ⟨hsy, hsA₁⟩, hsA₁⟩
    let w₁ := ssepPeriodicArcWalk a hmL rfl hmid_sdiff₁
    let w₂ := ssepPeriodicArcWalk b (Nat.sub_le L m) hmidA₂ hmid_sdiff₂
    have hkm : k ≤ m :=
      (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_periodicArc a hmL)
    have hNkLm : N - k ≤ L - m := by
      have hsub : x.sites \ A₁ ⊆ Finset.univ \ A₁ :=
        Finset.sdiff_subset_sdiff (Finset.subset_univ x.sites) (Subset.refl A₁)
      have hcard_compl : (Finset.univ \ A₁).card = L - m := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          card_periodicArc a hmL]
      have hle := (Finset.card_le_card hsub).trans_eq hcard_compl
      rw [hsdiff₁, hxA₂] at hle
      exact hle
    have hbound := arc_split_bound_le_half hmL hm hkm hkN hNkLm
    ⟨w₁.1.append w₂.1, by
      rw [SimpleGraph.Walk.length_append]
      exact (Nat.add_le_add w₁.2 w₂.2).trans hbound⟩

private lemma periodic_diam_eq_of_formula {N L d : ℕ} (hNL : N ≤ L := by decide)
    (hd : (N * (L - N) + 1) / 2 = d := by rfl) :
    (ssepPeriodicGraph N L).diam = d :=
  (ssep_diameters hNL).2.trans hd

/-- Verification of all 51 entries of Table 1 (`L = 4..12`, `1 ≤ N ≤ min L 6`) against the exact
periodic SSEP diameter formula. -/
theorem table1_ssep_diam_verification :
    (ssepPeriodicGraph 1 4).diam = 2 ∧ (ssepPeriodicGraph 2 4).diam = 2 ∧
    (ssepPeriodicGraph 3 4).diam = 2 ∧ (ssepPeriodicGraph 4 4).diam = 0 ∧
    (ssepPeriodicGraph 1 5).diam = 2 ∧ (ssepPeriodicGraph 2 5).diam = 3 ∧
    (ssepPeriodicGraph 3 5).diam = 3 ∧ (ssepPeriodicGraph 4 5).diam = 2 ∧
    (ssepPeriodicGraph 5 5).diam = 0 ∧
    (ssepPeriodicGraph 1 6).diam = 3 ∧ (ssepPeriodicGraph 2 6).diam = 4 ∧
    (ssepPeriodicGraph 3 6).diam = 5 ∧ (ssepPeriodicGraph 4 6).diam = 4 ∧
    (ssepPeriodicGraph 5 6).diam = 3 ∧ (ssepPeriodicGraph 6 6).diam = 0 ∧
    (ssepPeriodicGraph 1 7).diam = 3 ∧ (ssepPeriodicGraph 2 7).diam = 5 ∧
    (ssepPeriodicGraph 3 7).diam = 6 ∧ (ssepPeriodicGraph 4 7).diam = 6 ∧
    (ssepPeriodicGraph 5 7).diam = 5 ∧ (ssepPeriodicGraph 6 7).diam = 3 ∧
    (ssepPeriodicGraph 1 8).diam = 4 ∧ (ssepPeriodicGraph 2 8).diam = 6 ∧
    (ssepPeriodicGraph 3 8).diam = 8 ∧ (ssepPeriodicGraph 4 8).diam = 8 ∧
    (ssepPeriodicGraph 5 8).diam = 8 ∧ (ssepPeriodicGraph 6 8).diam = 6 ∧
    (ssepPeriodicGraph 1 9).diam = 4 ∧ (ssepPeriodicGraph 2 9).diam = 7 ∧
    (ssepPeriodicGraph 3 9).diam = 9 ∧ (ssepPeriodicGraph 4 9).diam = 10 ∧
    (ssepPeriodicGraph 5 9).diam = 10 ∧ (ssepPeriodicGraph 6 9).diam = 9 ∧
    (ssepPeriodicGraph 1 10).diam = 5 ∧ (ssepPeriodicGraph 2 10).diam = 8 ∧
    (ssepPeriodicGraph 3 10).diam = 11 ∧ (ssepPeriodicGraph 4 10).diam = 12 ∧
    (ssepPeriodicGraph 5 10).diam = 13 ∧ (ssepPeriodicGraph 6 10).diam = 12 ∧
    (ssepPeriodicGraph 1 11).diam = 5 ∧ (ssepPeriodicGraph 2 11).diam = 9 ∧
    (ssepPeriodicGraph 3 11).diam = 12 ∧ (ssepPeriodicGraph 4 11).diam = 14 ∧
    (ssepPeriodicGraph 5 11).diam = 15 ∧ (ssepPeriodicGraph 6 11).diam = 15 ∧
    (ssepPeriodicGraph 1 12).diam = 6 ∧ (ssepPeriodicGraph 2 12).diam = 10 ∧
    (ssepPeriodicGraph 3 12).diam = 14 ∧ (ssepPeriodicGraph 4 12).diam = 16 ∧
    (ssepPeriodicGraph 5 12).diam = 18 ∧ (ssepPeriodicGraph 6 12).diam = 18 := by
  iterate 50 refine ⟨periodic_diam_eq_of_formula, ?_⟩
  exact periodic_diam_eq_of_formula

end Papers.arxiv_2311_17346
