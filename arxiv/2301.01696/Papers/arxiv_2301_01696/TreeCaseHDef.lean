module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.GridFamilies
public import Papers.arxiv_2301_01696.TreePrimrec

import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith

/-!
# Section 4.1 Part 2 (Unbounded `hal`-Number): Quotient Pattern `Q_H`, Certificate, and Finder

This module defines the Section 4.1 quotient pattern `caseHQ k d juncs` (`def:Q_tau_caseH`,
`Pictures/HatGDef.pdf`) built from the cubic Hamiltonian graph `Δ = hexWall k`
(`N = 2 * k * (2 * k)` vertices, Hamiltonian ordering `hexWallHamVert k`), its valid `k × k`
grid-minor certificate `caseHQCert k d juncs`, the core substitution map `caseHCoreMap`, and the
primitive-recursive finder `findCaseH` locating a closed strong `hal`-gadget with `N` junctions.
-/

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

/-! ### 1. Hamiltonian Involution and Chord Matching on `hexWall k` -/

section CaseHChord

/-- `hexWallHamVert k` is an involution on `{0, ..., (2k)^2 - 1}`: it preserves the row `t / (2k)`
and either leaves the column `t % (2k)` unchanged (even rows) or reflects it (odd rows). -/
public theorem hexWallHamVert_invol {k t : ℕ} (hk : 2 ≤ k) (ht : t < 2 * k * (2 * k)) :
    hexWallHamVert k (hexWallHamVert k t) = t := by
  set m := 2 * k with hm
  have hm0 : 0 < m := by omega
  have hrm : t / m < m := Nat.div_lt_of_lt_mul ht
  have hcm : t % m < m := Nat.mod_lt t hm0
  have ht_eq : t / m * m + t % m = t := by rw [Nat.mul_comm, Nat.div_add_mod]
  have hinner : hexWallHamVert k t =
      if t / m % 2 = 0 then t / m * m + t % m else t / m * m + (m - 1 - t % m) := rfl
  rw [hinner]
  split_ifs with hev
  · rw [ht_eq]
    simp only [hexWallHamVert_def]
    rw [← hm]
    simp only [hev, ↓reduceIte, ht_eq]
  · have hlt : m - 1 - t % m < m := by omega
    have hd : (t / m * m + (m - 1 - t % m)) / m = t / m := by
      rw [Nat.mul_comm (t / m) m, Nat.mul_add_div hm0, Nat.div_eq_of_lt hlt, Nat.add_zero]
    have hmo : (t / m * m + (m - 1 - t % m)) % m = m - 1 - t % m := by
      rw [Nat.mul_comm (t / m) m, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    simp only [hexWallHamVert_def]
    rw [← hm, hd, hmo]
    simp only [hev, ↓reduceIte, show m - 1 - (m - 1 - t % m) = t % m by omega, ht_eq]

/-- In `hexWall k`, the unique neighbour of `hexWallHamVert k j` NOT adjacent to it along the
Hamiltonian cycle `hexWallHamVert k 0, ..., hexWallHamVert k (N - 1)`. -/
@[expose]
public def chordNbr (k j : ℕ) : ℕ :=
  let N := 2 * k * (2 * k)
  let u := hexWallHamVert k j
  let prev := hexWallHamVert k ((j + N - 1) % N)
  let next := hexWallHamVert k ((j + 1) % N)
  let n0 := hexWallNbr k u 0
  let n1 := hexWallNbr k u 1
  if n0 ≠ prev ∧ n0 ≠ next then n0
  else if n1 ≠ prev ∧ n1 ≠ next then n1
  else hexWallNbr k u 2

/-- The Hamiltonian cycle position of `chordNbr k j`. -/
@[expose]
public def chordPartner (k j : ℕ) : ℕ :=
  hexWallHamVert k (chordNbr k j)

public theorem chordNbr_spec {k j : ℕ} (hk : 2 ≤ k) (hj : j < 2 * k * (2 * k)) :
    chordNbr k j < 2 * k * (2 * k) ∧
    (hexWall k).toSimpleGraph.Adj (hexWallHamVert k j) (chordNbr k j) ∧
    chordNbr k j ≠ hexWallHamVert k ((j + 2 * k * (2 * k) - 1) % (2 * k * (2 * k))) ∧
    chordNbr k j ≠ hexWallHamVert k ((j + 1) % (2 * k * (2 * k))) := by
  set N := 2 * k * (2 * k) with hN
  have hN4 : 4 ≤ N := by rw [hN]; nlinarith
  set u := hexWallHamVert k j
  have hu : u < N := hexWallHamVert_lt hk hj
  set prev := hexWallHamVert k ((j + N - 1) % N)
  set next := hexWallHamVert k ((j + 1) % N)
  have hprev_lt : (j + N - 1) % N < N := Nat.mod_lt _ (by omega)
  have hnext_lt : (j + 1) % N < N := Nat.mod_lt _ (by omega)
  have hadj_next : (hexWall k).toSimpleGraph.Adj u next := hexWallHamVert_cycle hk hj
  have hadj_prev : (hexWall k).toSimpleGraph.Adj u prev := by
    have hcyc := hexWallHamVert_cycle hk hprev_lt
    have hmod : ((j + N - 1) % N + 1) % N = j := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show j + N - 1 + 1 = j + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    rw [hmod] at hcyc
    exact hcyc.symm
  have hpn_ne : prev ≠ next := by
    intro h
    have hinj := (hexWallHamVert_bij hk).1
    have hfin := hinj (a₁ := ⟨(j + N - 1) % N, hprev_lt⟩) (a₂ := ⟨(j + 1) % N, hnext_lt⟩)
      (Fin.ext h)
    have heq : (j + N - 1) % N = (j + 1) % N := congrArg Fin.val hfin
    by_cases hj0 : j = 0
    · subst hj0
      rw [Nat.mod_eq_of_lt (by omega : 0 + N - 1 < N), Nat.mod_eq_of_lt (by omega : 1 < N)] at heq
      omega
    · by_cases hj1 : j + 1 < N
      · rw [show j + N - 1 = (j - 1) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hj1] at heq
        omega
      · have hjN : j = N - 1 := by omega
        subst hjN
        rw [show N - 1 + N - 1 = (N - 2) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), show N - 1 + 1 = N by omega, Nat.mod_self] at heq
        omega
  obtain ⟨iP, hiP, _⟩ := (hexWall_adj_iff_exists_nbr hk hu).mp hadj_prev
  obtain ⟨iN, hiN, _⟩ := (hexWall_adj_iff_exists_nbr hk hu).mp hadj_next
  have hnbr_lt : ∀ a : Fin 3, hexWallNbr k u a < N := fun a =>
    ((hexWall_adj_iff hk).mp (hexWallNbr_adj hk hu a)).2.1
  have hnbr_inj : ∀ a b : Fin 3, hexWallNbr k u a = hexWallNbr k u b → a = b := by
    intro a b hab
    obtain ⟨c, _, hc⟩ := (hexWall_adj_iff_exists_nbr hk hu).mp (hexWallNbr_adj hk hu a)
    exact (hc a rfl).trans (hc b hab.symm).symm
  unfold chordNbr
  dsimp only
  split_ifs with h0 h1
  · exact ⟨hnbr_lt 0, hexWallNbr_adj hk hu 0, h0.1, h0.2⟩
  · exact ⟨hnbr_lt 1, hexWallNbr_adj hk hu 1, h1.1, h1.2⟩
  · refine ⟨hnbr_lt 2, hexWallNbr_adj hk hu 2, ?_, ?_⟩
    · intro h2p
      have h2iP : (⟨2, by omega⟩ : Fin 3) = iP := hnbr_inj _ _ (h2p.trans hiP.symm)
      push Not at h0 h1
      have h0e : hexWallNbr k u 0 = prev ∨ hexWallNbr k u 0 = next := by
        by_cases hp : hexWallNbr k u 0 = prev
        · exact Or.inl hp
        · exact Or.inr (h0 hp)
      have h1e : hexWallNbr k u 1 = prev ∨ hexWallNbr k u 1 = next := by
        by_cases hp : hexWallNbr k u 1 = prev
        · exact Or.inl hp
        · exact Or.inr (h1 hp)
      rcases h0e with h0p | h0n
      · have := hnbr_inj ⟨0, by omega⟩ iP (h0p.trans hiP.symm); rw [← h2iP] at this; simp at this
      · rcases h1e with h1p | h1n
        · have := hnbr_inj ⟨1, by omega⟩ iP (h1p.trans hiP.symm); rw [← h2iP] at this; simp at this
        · have := hnbr_inj ⟨0, by omega⟩ ⟨1, by omega⟩ (h0n.trans h1n.symm); simp at this
    · intro h2n
      have h2iN : (⟨2, by omega⟩ : Fin 3) = iN := hnbr_inj _ _ (h2n.trans hiN.symm)
      push Not at h0 h1
      have h0e : hexWallNbr k u 0 = prev ∨ hexWallNbr k u 0 = next := by
        by_cases hp : hexWallNbr k u 0 = prev
        · exact Or.inl hp
        · exact Or.inr (h0 hp)
      have h1e : hexWallNbr k u 1 = prev ∨ hexWallNbr k u 1 = next := by
        by_cases hp : hexWallNbr k u 1 = prev
        · exact Or.inl hp
        · exact Or.inr (h1 hp)
      rcases h0e with h0p | h0n
      · rcases h1e with h1p | h1n
        · have := hnbr_inj ⟨0, by omega⟩ ⟨1, by omega⟩ (h0p.trans h1p.symm); simp at this
        · have := hnbr_inj ⟨1, by omega⟩ iN (h1n.trans hiN.symm); rw [← h2iN] at this; simp at this
      · have := hnbr_inj ⟨0, by omega⟩ iN (h0n.trans hiN.symm); rw [← h2iN] at this; simp at this

public theorem chordPartner_lt {k j : ℕ} (hk : 2 ≤ k) (hj : j < 2 * k * (2 * k)) :
    chordPartner k j < 2 * k * (2 * k) :=
  hexWallHamVert_lt hk (chordNbr_spec hk hj).1

public theorem chordPartner_adj {k j : ℕ} (hk : 2 ≤ k) (hj : j < 2 * k * (2 * k)) :
    (hexWall k).toSimpleGraph.Adj (hexWallHamVert k j)
      (hexWallHamVert k (chordPartner k j)) := by
  unfold chordPartner
  rw [hexWallHamVert_invol hk (chordNbr_spec hk hj).1]
  exact (chordNbr_spec hk hj).2.1

public theorem chordPartner_ne {k j : ℕ} (hk : 2 ≤ k) (hj : j < 2 * k * (2 * k)) :
    chordPartner k j ≠ j ∧
    chordPartner k j ≠ (j + 2 * k * (2 * k) - 1) % (2 * k * (2 * k)) ∧
    chordPartner k j ≠ (j + 1) % (2 * k * (2 * k)) := by
  have hspec := chordNbr_spec hk hj
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have hadj := chordPartner_adj hk hj
    rw [heq] at hadj
    exact (hexWall k).toSimpleGraph.loopless.irrefl _ hadj
  · intro heq
    have := congrArg (hexWallHamVert k) heq
    unfold chordPartner at this
    rw [hexWallHamVert_invol hk hspec.1] at this
    exact hspec.2.2.1 this
  · intro heq
    have := congrArg (hexWallHamVert k) heq
    unfold chordPartner at this
    rw [hexWallHamVert_invol hk hspec.1] at this
    exact hspec.2.2.2 this

/-- Every edge of `hexWall k` between Hamiltonian positions `i` and `j` is either a Hamiltonian
cycle edge (`j = (i + 1) % N` or `i = (j + 1) % N`) or the chord edge `j = chordPartner k i`. -/
public theorem hexWall_adj_ham_or_chord {k i j : ℕ} (hk : 2 ≤ k)
    (hi : i < 2 * k * (2 * k)) (hj : j < 2 * k * (2 * k))
    (hadj : (hexWall k).toSimpleGraph.Adj (hexWallHamVert k i) (hexWallHamVert k j)) :
    j = (i + 1) % (2 * k * (2 * k)) ∨ i = (j + 1) % (2 * k * (2 * k)) ∨
      j = chordPartner k i := by
  set N := 2 * k * (2 * k) with hN
  have hN4 : 4 ≤ N := by rw [hN]; nlinarith
  set u := hexWallHamVert k i
  have hu : u < N := hexWallHamVert_lt hk hi
  have hprev_lt : (i + N - 1) % N < N := Nat.mod_lt _ (by omega)
  have hnext_lt : (i + 1) % N < N := Nat.mod_lt _ (by omega)
  have hadj_next : (hexWall k).toSimpleGraph.Adj u (hexWallHamVert k ((i + 1) % N)) :=
    hexWallHamVert_cycle hk hi
  have hadj_prev : (hexWall k).toSimpleGraph.Adj u (hexWallHamVert k ((i + N - 1) % N)) := by
    have hcyc := hexWallHamVert_cycle hk hprev_lt
    have hmod : ((i + N - 1) % N + 1) % N = i := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show i + N - 1 + 1 = i + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    rw [hmod] at hcyc
    exact hcyc.symm
  have hadj_ch := chordPartner_adj hk hi
  have hcp_lt := chordPartner_lt hk hi
  have hcp_ne := chordPartner_ne hk hi
  have hpn_ne : (i + N - 1) % N ≠ (i + 1) % N := by
    intro heq
    by_cases hi0 : i = 0
    · subst hi0
      rw [Nat.mod_eq_of_lt (by omega : 0 + N - 1 < N), Nat.mod_eq_of_lt (by omega : 1 < N)] at heq
      omega
    · by_cases hi1 : i + 1 < N
      · rw [show i + N - 1 = (i - 1) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hi1] at heq
        omega
      · have hiN : i = N - 1 := by omega
        subst hiN
        rw [show N - 1 + N - 1 = (N - 2) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), show N - 1 + 1 = N by omega, Nat.mod_self] at heq
        omega
  -- `u` has exactly 3 neighbours in `hexWall k` (`hexWallNbr k u 0, 1, 2`), and the 3 distinct
  -- vertices `prev, next, chord` exhaust them!
  obtain ⟨aP, haP, _⟩ := (hexWall_adj_iff_exists_nbr hk hu).mp hadj_prev
  obtain ⟨aN, haN, _⟩ := (hexWall_adj_iff_exists_nbr hk hu).mp hadj_next
  obtain ⟨aC, haC, _⟩ := (hexWall_adj_iff_exists_nbr hk hu).mp hadj_ch
  obtain ⟨aJ, haJ, _⟩ := (hexWall_adj_iff_exists_nbr hk hu).mp hadj
  have hinj_ham : ∀ x y, x < N → y < N → hexWallHamVert k x = hexWallHamVert k y → x = y := by
    intro x y hx hy hxy
    exact congrArg Fin.val ((hexWallHamVert_bij hk).1 (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Fin.ext hxy))
  have hPN : aP ≠ aN := fun h => hpn_ne (hinj_ham _ _ hprev_lt hnext_lt (haP.symm.trans (h ▸ haN)))
  have hPC : aP ≠ aC := fun h =>
    hcp_ne.2.1 (hinj_ham _ _ hcp_lt hprev_lt (haC.symm.trans (h ▸ haP)))
  have hNC : aN ≠ aC := fun h =>
    hcp_ne.2.2 (hinj_ham _ _ hcp_lt hnext_lt (haC.symm.trans (h ▸ haN)))
  have hJ_in : aJ = aP ∨ aJ = aN ∨ aJ = aC := by omega
  rcases hJ_in with rfl | rfl | rfl
  · right; left
    have hj_eq : j = (i + N - 1) % N := hinj_ham j _ hj hprev_lt (haJ.symm.trans haP)
    rw [hj_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show i + N - 1 + 1 = i + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · left
    exact hinj_ham j _ hj hnext_lt (haJ.symm.trans haN)
  · right; right
    exact hinj_ham j _ hj hcp_lt (haJ.symm.trans haC)

public theorem chordPartner_invol {k j : ℕ} (hk : 2 ≤ k) (hj : j < 2 * k * (2 * k)) :
    chordPartner k (chordPartner k j) = j := by
  set N := 2 * k * (2 * k) with hN
  have hcp_lt := chordPartner_lt hk hj
  have hcp_ne := chordPartner_ne hk hj
  have hadj := (chordPartner_adj hk hj).symm
  rcases hexWall_adj_ham_or_chord hk hcp_lt hj hadj with h1 | h2 | h3
  · exfalso
    have hprev : chordPartner k j = (j + N - 1) % N := by
      have hN4 : 4 ≤ N := by rw [hN]; nlinarith
      by_cases hc : chordPartner k j + 1 < N
      · rw [Nat.mod_eq_of_lt hc] at h1
        conv_rhs => rw [h1]
        rw [show chordPartner k j + 1 + N - 1 = chordPartner k j + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hcp_lt]
      · have hce : chordPartner k j = N - 1 := by omega
        rw [hce, show N - 1 + 1 = N by omega, Nat.mod_self] at h1
        conv_rhs => rw [h1]
        rw [hce, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    exact hcp_ne.2.1 hprev
  · exfalso
    exact hcp_ne.2.2 h2
  · exact h3.symm

end CaseHChord

/-! ### 2. The Quotient Pattern `caseHQ k d juncs` and Grid-Minor Certificate `caseHQCert` -/

section CaseHGraph

/-- Spine length of the core path between the first and last junctions (`i_{N-1} - i_0`). -/
@[expose]
public def caseHCoreLen (k : ℕ) (juncs : List ℕ) : ℕ :=
  juncs.getD (2 * k * (2 * k) - 1) 0 - juncs.getD 0 0

public theorem caseHCoreLen_def (k : ℕ) (juncs : List ℕ) :
    caseHCoreLen k juncs = (juncs.getD (2 * k * (2 * k) - 1) 0 - juncs.getD 0 0) := rfl

/-- Position of the `r`-th junction along the core spine (`0 ≤ r < N`). -/
@[expose]
public def caseHJPos (juncs : List ℕ) (r : ℕ) : ℕ :=
  juncs.getD r 0 - juncs.getD 0 0

public theorem caseHJPos_def (juncs : List ℕ) (r : ℕ) :
    caseHJPos juncs r = (juncs.getD r 0 - juncs.getD 0 0) := rfl

/-- Interior vertex `w_r^t` (`1 ≤ t < d`) on the chord-half attached to junction `r`. -/
@[expose]
public def caseHRayVert (L d r t : ℕ) : ℕ :=
  (L + 1) + r * (d - 1) + (t - 1)

/-- Midpoint vertex `m(e)` shared by junction `r` and its chord partner `chordPartner k r`. -/
@[expose]
public def caseHMidVert (k L d r : ℕ) : ℕ :=
  (L + 1) + 2 * k * (2 * k) * (d - 1) + min r (chordPartner k r)

/-- Image of the `s`-th vertex (`0 ≤ s < d`, corresponding to ray vertex `r_j^{s+1}`) of the
`r`-th junction's length-`d` ray in `caseHQ k d juncs`. -/
@[expose]
public def caseHRayImg (k L d r s : ℕ) : ℕ :=
  if s + 1 < d then caseHRayVert L d r (s + 1) else caseHMidVert k L d r

public theorem caseHRayImg_def (k L d r s : ℕ) :
    caseHRayImg k L d r s = (
      if s + 1 < d then caseHRayVert L d r (s + 1) else caseHMidVert k L d r) := rfl

/-- Section 4.1 quotient pattern `Q(hexWall k, T, H)` (`def:Q_tau_caseH`). -/
@[expose]
public def caseHQ (k d : ℕ) (juncs : List ℕ) : Graph :=
  let N := 2 * k * (2 * k)
  let L := caseHCoreLen k juncs
  let spineV := List.range (L + 1)
  let rayV := (List.range N).flatMap fun r =>
    (List.range (d - 1)).map fun s => caseHRayVert L d r (s + 1)
  let midV := (List.range N).filterMap fun r =>
    if r < chordPartner k r then some (caseHMidVert k L d r) else none
  let spineE := (List.range L).map fun p => (p, p + 1)
  let rayE := (List.range N).flatMap fun r =>
    if d ≤ 1 then
      [(caseHJPos juncs r, caseHMidVert k L d r)]
    else
      [(caseHJPos juncs r, caseHRayVert L d r 1)] ++
      ((List.range (d - 2)).map fun s =>
        (caseHRayVert L d r (s + 1), caseHRayVert L d r (s + 2))) ++
      [(caseHRayVert L d r (d - 1), caseHMidVert k L d r)]
  { vertices := spineV ++ rayV ++ midV
    edges := spineE ++ rayE }

/-- Validity specification for a junction-index list `juncs` of a `hal`-gadget of order `d`. -/
public structure CaseHJuncSpec (k d : ℕ) (juncs : List ℕ) : Prop where
  hk : 2 ≤ k
  hd : 1 ≤ d
  hlen : juncs.length = 2 * k * (2 * k)
  hstep : ∀ r, r + 1 < 2 * k * (2 * k) →
    juncs.getD r 0 + 2 * d < juncs.getD (r + 1) 0

public theorem caseHJPos_strictMono {k d : ℕ} {juncs : List ℕ}
    (hj : CaseHJuncSpec k d juncs) {a b : ℕ} (hab : a < b) (hb : b < 2 * k * (2 * k)) :
    caseHJPos juncs a + 2 * d < caseHJPos juncs b := by
  have haux : ∀ m a, a + m + 1 < 2 * k * (2 * k) →
      juncs.getD a 0 + 2 * d < juncs.getD (a + m + 1) 0 := by
    intro m
    induction m with
    | zero => intro a ha; exact hj.hstep a ha
    | succ m ih =>
      intro a ha
      have h1 := ih a (by omega)
      have h2 := hj.hstep (a + m + 1) (by omega)
      have h3 : a + (m + 1) + 1 = a + m + 1 + 1 := by omega
      rw [h3]; omega
  have h0 : juncs.getD 0 0 ≤ juncs.getD a 0 := by
    by_cases ha0 : a = 0
    · subst ha0; exact le_rfl
    · have := haux (a - 1) 0 (by omega)
      have h1 : 0 + (a - 1) + 1 = a := by omega
      rw [h1] at this; omega
  have hdiff := haux (b - a - 1) a (by omega)
  have h1 : a + (b - a - 1) + 1 = b := by omega
  rw [h1] at hdiff
  unfold caseHJPos
  omega

public theorem caseHJPos_le_coreLen {k d : ℕ} {juncs : List ℕ}
    (hj : CaseHJuncSpec k d juncs) {r : ℕ} (hr : r < 2 * k * (2 * k)) :
    caseHJPos juncs r ≤ caseHCoreLen k juncs := by
  have hN : 4 ≤ 2 * k * (2 * k) := by nlinarith [hj.hk]
  by_cases hlast : r = 2 * k * (2 * k) - 1
  · subst hlast; exact le_rfl
  · have := caseHJPos_strictMono hj (by omega : r < 2 * k * (2 * k) - 1) (by omega)
    unfold caseHCoreLen caseHJPos at *; omega

public theorem caseHRayVert_bounds {k L d r t : ℕ} (hr : r < 2 * k * (2 * k))
    (ht1 : 1 ≤ t) (ht2 : t < d) :
    L + 1 ≤ caseHRayVert L d r t ∧
    caseHRayVert L d r t < (L + 1) + 2 * k * (2 * k) * (d - 1) := by
  unfold caseHRayVert
  constructor
  · omega
  · have hmul : (r + 1) * (d - 1) ≤ 2 * k * (2 * k) * (d - 1) :=
      Nat.mul_le_mul_right (d - 1) hr
    have hmul' : r * (d - 1) + (d - 1) = (r + 1) * (d - 1) := by ring
    omega

public theorem caseHRayVert_inj {L d r₁ t₁ r₂ t₂ : ℕ}
    (ht1a : 1 ≤ t₁) (ht1b : t₁ < d) (ht2a : 1 ≤ t₂) (ht2b : t₂ < d)
    (heq : caseHRayVert L d r₁ t₁ = caseHRayVert L d r₂ t₂) :
    r₁ = r₂ ∧ t₁ = t₂ := by
  unfold caseHRayVert at heq
  have hsub : (d - 1) * r₁ + (t₁ - 1) = (d - 1) * r₂ + (t₂ - 1) := by
    rw [Nat.mul_comm (d - 1) r₁, Nat.mul_comm (d - 1) r₂]; omega
  have hpos : 0 < d - 1 := by omega
  have hq : r₁ = r₂ := by
    have h1 := congrArg (· / (d - 1)) hsub
    rw [Nat.mul_add_div hpos, Nat.mul_add_div hpos,
      Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at h1
    omega
  subst hq
  exact ⟨rfl, by omega⟩

public theorem caseHMidVert_ge (k L d r : ℕ) :
    (L + 1) + 2 * k * (2 * k) * (d - 1) ≤ caseHMidVert k L d r := by
  unfold caseHMidVert; omega

public theorem caseHMidVert_symm {k L d r : ℕ} (hk : 2 ≤ k) (hr : r < 2 * k * (2 * k)) :
    caseHMidVert k L d (chordPartner k r) = caseHMidVert k L d r := by
  unfold caseHMidVert
  rw [chordPartner_invol hk hr, min_comm]

public theorem caseHMidVert_eq_iff {k L d r₁ r₂ : ℕ} (hk : 2 ≤ k)
    (hr₁ : r₁ < 2 * k * (2 * k)) (hr₂ : r₂ < 2 * k * (2 * k)) :
    caseHMidVert k L d r₁ = caseHMidVert k L d r₂ ↔
      r₁ = r₂ ∨ r₁ = chordPartner k r₂ := by
  constructor
  · intro heq
    unfold caseHMidVert at heq
    have hm : min r₁ (chordPartner k r₁) = min r₂ (chordPartner k r₂) := by omega
    rcases min_choice r₁ (chordPartner k r₁) with h1 | h1 <;>
      rcases min_choice r₂ (chordPartner k r₂) with h2 | h2
    · left; omega
    · right; omega
    · right
      have hcp : chordPartner k r₁ = r₂ := by omega
      rw [← hcp, chordPartner_invol hk hr₁]
    · left
      have hcp : chordPartner k r₁ = chordPartner k r₂ := by omega
      have := congrArg (chordPartner k) hcp
      rwa [chordPartner_invol hk hr₁, chordPartner_invol hk hr₂] at this
  · rintro (rfl | rfl)
    · rfl
    · exact caseHMidVert_symm hk hr₂

public theorem caseHQ_mem_vertices_iff {k d : ℕ} {juncs : List ℕ}
    (hk : 2 ≤ k) {q : ℕ} :
    q ∈ (caseHQ k d juncs).vertices ↔
      q ≤ caseHCoreLen k juncs ∨
      (∃ r < 2 * k * (2 * k), ∃ t, 1 ≤ t ∧ t < d ∧
        q = caseHRayVert (caseHCoreLen k juncs) d r t) ∨
      (∃ r < 2 * k * (2 * k), q = caseHMidVert k (caseHCoreLen k juncs) d r) := by
  set N := 2 * k * (2 * k)
  set L := caseHCoreLen k juncs
  unfold caseHQ
  simp only [List.mem_append, List.mem_range, List.mem_flatMap, List.mem_map, List.mem_filterMap]
  constructor
  · rintro ((hq | ⟨r, hr, s, hs, rfl⟩) | ⟨r, hr, hif⟩)
    · left; omega
    · right; left; exact ⟨r, hr, s + 1, by omega, by omega, rfl⟩
    · split_ifs at hif with hlt
      simp only [Option.some.injEq] at hif
      right; right; exact ⟨r, hr, hif.symm⟩
  · rintro (hq | ⟨r, hr, t, ht1, ht2, rfl⟩ | ⟨r, hr, rfl⟩)
    · left; left; omega
    · left; right
      refine ⟨r, hr, t - 1, by omega, ?_⟩
      congr 1; omega
    · right
      have hcp_lt := chordPartner_lt hk hr
      have hcp_ne := (chordPartner_ne hk hr).1
      rcases lt_or_gt_of_ne hcp_ne with hlt | hgt
      · refine ⟨chordPartner k r, hcp_lt, ?_⟩
        rw [chordPartner_invol hk hr]
        simp only [hlt, ↓reduceIte]
        exact congrArg some (caseHMidVert_symm hk hr)
      · refine ⟨r, hr, ?_⟩
        simp only [hgt, ↓reduceIte]
        rfl

public theorem caseHQ_mem_edges_iff {k d : ℕ} {juncs : List ℕ} {a b : ℕ} :
    (a, b) ∈ (caseHQ k d juncs).edges ↔
      (∃ p < caseHCoreLen k juncs, a = p ∧ b = p + 1) ∨
      (∃ r < 2 * k * (2 * k),
        (d ≤ 1 ∧ a = caseHJPos juncs r ∧ b = caseHMidVert k (caseHCoreLen k juncs) d r) ∨
        (2 ≤ d ∧ a = caseHJPos juncs r ∧ b = caseHRayVert (caseHCoreLen k juncs) d r 1) ∨
        (2 ≤ d ∧ ∃ t, 1 ≤ t ∧ t + 1 < d ∧
          a = caseHRayVert (caseHCoreLen k juncs) d r t ∧
          b = caseHRayVert (caseHCoreLen k juncs) d r (t + 1)) ∨
        (2 ≤ d ∧ a = caseHRayVert (caseHCoreLen k juncs) d r (d - 1) ∧
          b = caseHMidVert k (caseHCoreLen k juncs) d r)) := by
  unfold caseHQ
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap, Prod.mk.injEq]
  constructor
  · rintro (⟨p, hp, rfl, rfl⟩ | ⟨r, hr, hre⟩)
    · left; exact ⟨p, hp, rfl, rfl⟩
    · right; refine ⟨r, hr, ?_⟩
      split_ifs at hre with hd1
      · rw [List.mem_singleton] at hre
        rcases Prod.mk.inj hre with ⟨rfl, rfl⟩
        exact Or.inl ⟨hd1, rfl, rfl⟩
      · simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range,
          Prod.mk.injEq] at hre
        rcases hre with (⟨rfl, rfl⟩ | ⟨s, hs, rfl, rfl⟩) | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨by omega, rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, s + 1, by omega, by omega, rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, rfl, rfl⟩))
  · rintro (⟨p, hp, ha, hb⟩ | ⟨r, hr, hre⟩)
    · left; exact ⟨p, hp, ha.symm, hb.symm⟩
    · right; refine ⟨r, hr, ?_⟩
      rcases hre with ⟨hd1, rfl, rfl⟩ | ⟨hd2, rfl, rfl⟩ | ⟨hd2, t, ht1, ht2, rfl, rfl⟩ |
        ⟨hd2, rfl, rfl⟩
      · simp [hd1]
      · simp [show ¬ d ≤ 1 by omega]
      · simp only [show ¬ d ≤ 1 by omega, ↓reduceIte, List.mem_append, List.mem_singleton,
          List.mem_map, List.mem_range, Prod.mk.injEq]
        left; right; exact ⟨t - 1, by omega, by simp [show t - 1 + 1 = t by omega],
          by simp [show t - 1 + 2 = t + 1 by omega]⟩
      · simp [show ¬ d ≤ 1 by omega]

public theorem caseHQ_adj_spine {k d : ℕ} {juncs : List ℕ} (hk : 2 ≤ k)
    {p : ℕ} (hp : p < caseHCoreLen k juncs) :
    (caseHQ k d juncs).toSimpleGraph.Adj p (p + 1) := by
  have _ := hk
  rw [Graph.toSimpleGraph_adj]
  refine ⟨by omega, Or.inl ?_⟩
  exact caseHQ_mem_edges_iff.mpr (Or.inl ⟨p, hp, rfl, rfl⟩)

public theorem caseHQ_adj_junc_mid {k d : ℕ} {juncs : List ℕ}
    (hj : CaseHJuncSpec k d juncs) (hd1 : d = 1) {r : ℕ} (hr : r < 2 * k * (2 * k)) :
    (caseHQ k d juncs).toSimpleGraph.Adj (caseHJPos juncs r)
      (caseHMidVert k (caseHCoreLen k juncs) d r) := by
  have hle := caseHJPos_le_coreLen hj hr
  have hge := caseHMidVert_ge k (caseHCoreLen k juncs) d r
  rw [Graph.toSimpleGraph_adj]
  refine ⟨by omega, Or.inl ?_⟩
  exact caseHQ_mem_edges_iff.mpr (Or.inr ⟨r, hr, Or.inl ⟨by omega, rfl, rfl⟩⟩)

public theorem caseHQ_adj_junc_ray {k d : ℕ} {juncs : List ℕ}
    (hj : CaseHJuncSpec k d juncs) (hd2 : 2 ≤ d) {r : ℕ} (hr : r < 2 * k * (2 * k)) :
    (caseHQ k d juncs).toSimpleGraph.Adj (caseHJPos juncs r)
      (caseHRayVert (caseHCoreLen k juncs) d r 1) := by
  have hle := caseHJPos_le_coreLen hj hr
  have hbd := (caseHRayVert_bounds (L := caseHCoreLen k juncs) hr le_rfl (by omega : 1 < d)).1
  rw [Graph.toSimpleGraph_adj]
  refine ⟨by omega, Or.inl ?_⟩
  exact caseHQ_mem_edges_iff.mpr (Or.inr ⟨r, hr, Or.inr (Or.inl ⟨hd2, rfl, rfl⟩)⟩)

public theorem caseHQ_adj_ray_step {k d : ℕ} {juncs : List ℕ}
    (hd2 : 2 ≤ d) {r t : ℕ} (hr : r < 2 * k * (2 * k)) (ht1 : 1 ≤ t) (ht2 : t + 1 < d) :
    (caseHQ k d juncs).toSimpleGraph.Adj
      (caseHRayVert (caseHCoreLen k juncs) d r t)
      (caseHRayVert (caseHCoreLen k juncs) d r (t + 1)) := by
  rw [Graph.toSimpleGraph_adj]
  refine ⟨by unfold caseHRayVert; omega, Or.inl ?_⟩
  exact caseHQ_mem_edges_iff.mpr
    (Or.inr ⟨r, hr, Or.inr (Or.inr (Or.inl ⟨hd2, t, ht1, ht2, rfl, rfl⟩))⟩)

public theorem caseHQ_adj_ray_mid {k d : ℕ} {juncs : List ℕ}
    (hd2 : 2 ≤ d) {r : ℕ} (hr : r < 2 * k * (2 * k)) :
    (caseHQ k d juncs).toSimpleGraph.Adj
      (caseHRayVert (caseHCoreLen k juncs) d r (d - 1))
      (caseHMidVert k (caseHCoreLen k juncs) d r) := by
  have h1 := (caseHRayVert_bounds (L := caseHCoreLen k juncs) hr
    (by omega : 1 ≤ d - 1) (by omega : d - 1 < d)).2
  have h2 := caseHMidVert_ge k (caseHCoreLen k juncs) d r
  rw [Graph.toSimpleGraph_adj]
  refine ⟨by omega, Or.inl ?_⟩
  exact caseHQ_mem_edges_iff.mpr (Or.inr ⟨r, hr, Or.inr (Or.inr (Or.inr ⟨hd2, rfl, rfl⟩))⟩)

/-- `caseHQ k d juncs` has no isolated vertices whenever `CaseHJuncSpec k d juncs` holds. -/
public theorem caseHQ_noIsolated {k d : ℕ} {juncs : List ℕ}
    (hj : CaseHJuncSpec k d juncs) :
    NoIsolated (caseHQ k d juncs).induced := by
  rintro ⟨q, hq⟩
  have hN : 4 ≤ 2 * k * (2 * k) := by nlinarith [hj.hk]
  have hd1_le := hj.hd
  have hL : 0 < caseHCoreLen k juncs := by
    have := caseHJPos_strictMono hj (by omega : 0 < 2 * k * (2 * k) - 1) (by omega)
    unfold caseHCoreLen caseHJPos at *; omega
  rw [caseHQ_mem_vertices_iff hj.hk] at hq
  rcases hq with hp | ⟨r, hr, t, ht1, ht2, rfl⟩ | ⟨r, hr, rfl⟩
  · by_cases hlt : q < caseHCoreLen k juncs
    · exact ⟨⟨q + 1, (caseHQ_mem_vertices_iff hj.hk).mpr (Or.inl (by omega))⟩,
        caseHQ_adj_spine hj.hk hlt⟩
    · have hq1 : q - 1 < caseHCoreLen k juncs := by omega
      exact ⟨⟨q - 1, (caseHQ_mem_vertices_iff hj.hk).mpr (Or.inl (by omega))⟩,
        by simpa [show q - 1 + 1 = q by omega] using (caseHQ_adj_spine (d := d) hj.hk hq1).symm⟩
  · by_cases ht1' : t = 1
    · subst ht1'
      exact ⟨⟨caseHJPos juncs r,
        (caseHQ_mem_vertices_iff hj.hk).mpr (Or.inl (caseHJPos_le_coreLen hj hr))⟩,
        (caseHQ_adj_junc_ray hj (by omega) hr).symm⟩
    · exact ⟨⟨caseHRayVert (caseHCoreLen k juncs) d r (t - 1),
        (caseHQ_mem_vertices_iff hj.hk).mpr
          (Or.inr (Or.inl ⟨r, hr, t - 1, by omega, by omega, rfl⟩))⟩,
        by simpa [show t - 1 + 1 = t by omega] using
          (caseHQ_adj_ray_step (by omega) hr (by omega : 1 ≤ t - 1) (by omega)).symm⟩
  · by_cases hd1 : d = 1
    · exact ⟨⟨caseHJPos juncs r,
        (caseHQ_mem_vertices_iff hj.hk).mpr (Or.inl (caseHJPos_le_coreLen hj hr))⟩,
        (caseHQ_adj_junc_mid hj hd1 hr).symm⟩
    · exact ⟨⟨caseHRayVert (caseHCoreLen k juncs) d r (d - 1),
        (caseHQ_mem_vertices_iff hj.hk).mpr
          (Or.inr (Or.inl ⟨r, hr, d - 1, by omega, by omega, rfl⟩))⟩,
        (caseHQ_adj_ray_mid (by omega) hr).symm⟩

/-- Branch bag in `caseHQ k d juncs` attached to a single Hamiltonian position `r < N - 1`:
the spine segment `[jPos r, jPos (r+1))`, its ray interior vertices, and (if `r < chordPartner k r`)
its chord midpoint. -/
@[expose]
public def caseHVertBag (k d : ℕ) (juncs : List ℕ) (r : ℕ) : List ℕ :=
  let L := caseHCoreLen k juncs
  let p0 := caseHJPos juncs r
  let p1 := caseHJPos juncs (r + 1)
  let seg := (List.range (p1 - p0)).map fun s => p0 + s
  let ray := (List.range (d - 1)).map fun s => caseHRayVert L d r (s + 1)
  let mid := if r < chordPartner k r then [caseHMidVert k L d r] else []
  seg ++ ray ++ mid

/-- Explicit `k × k` grid-minor certificate for `caseHQ k d juncs`: each cell `(a, b)` takes the
union of `caseHVertBag` for the two `hexWall k` vertices `a * (2k) + 2*b` and `a * (2k) + 2*b + 1`
(both in row `a < k`, so never touching the deleted edge `{v_{N-1}, v_0}`). -/
@[expose]
public def caseHQCert (k d : ℕ) (juncs : List ℕ) : GridMinorCert :=
  let m := 2 * k
  { pattern := caseHQ k d juncs
    k := k
    cell := (List.range k).flatMap fun a =>
      (List.range k).flatMap fun b =>
        let r0 := hexWallHamVert k (a * m + 2 * b)
        let r1 := hexWallHamVert k (a * m + (2 * b + 1))
        ((caseHVertBag k d juncs r0).map fun q => (q, (a, b))) ++
        ((caseHVertBag k d juncs r1).map fun q => (q, (a, b))) }

private theorem hexWallHamVert_row_lt {k a c : ℕ} (hk : 2 ≤ k) (ha : a < k) (hc : c < 2 * k) :
    hexWallHamVert k (a * (2 * k) + c) < k * (2 * k) := by
  set m := 2 * k with hm
  have hm0 : 0 < m := by omega
  have hd : (a * m + c) / m = a := by
    rw [Nat.mul_comm a m, Nat.mul_add_div hm0, Nat.div_eq_of_lt hc, Nat.add_zero]
  have hmo : (a * m + c) % m = c := by
    rw [Nat.mul_comm a m, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  simp only [hexWallHamVert_def]
  rw [← hm, hd, hmo]
  split_ifs
  · have h1 : (a + 1) * m ≤ k * m := Nat.mul_le_mul_right m ha
    have h2 : a * m + m = (a + 1) * m := by ring
    omega
  · have h1 : (a + 1) * m ≤ k * m := Nat.mul_le_mul_right m ha
    have h2 : a * m + m = (a + 1) * m := by ring
    omega

private theorem hexWallHamVert_pair_consec {k a b : ℕ} (hk : 2 ≤ k) (_ha : a < k) (hb : b < k) :
    let m := 2 * k
    let r0 := hexWallHamVert k (a * m + 2 * b)
    let r1 := hexWallHamVert k (a * m + (2 * b + 1))
    (a % 2 = 0 → r1 = r0 + 1) ∧ (a % 2 ≠ 0 → r0 = r1 + 1) := by
  set m := 2 * k with hm
  have hm0 : 0 < m := by omega
  have hd0 : (a * m + 2 * b) / m = a := by
    rw [Nat.mul_comm a m, Nat.mul_add_div hm0, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hm0' : (a * m + 2 * b) % m = 2 * b := by
    rw [Nat.mul_comm a m, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hd1 : (a * m + (2 * b + 1)) / m = a := by
    rw [Nat.mul_comm a m, Nat.mul_add_div hm0, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hm1' : (a * m + (2 * b + 1)) % m = 2 * b + 1 := by
    rw [Nat.mul_comm a m, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  dsimp only
  simp only [hexWallHamVert_def]
  rw [← hm, hd0, hm0', hd1, hm1']
  constructor
  · intro hev; simp only [hev, ↓reduceIte]; omega
  · intro hodd; simp only [hodd, ↓reduceIte]; omega

private theorem caseHVertBag_nodup {k d : ℕ} {juncs : List ℕ}
    (hj : CaseHJuncSpec k d juncs) {r : ℕ} (hr : r + 1 < 2 * k * (2 * k)) :
    (caseHVertBag k d juncs r).Nodup := by
  set L := caseHCoreLen k juncs with hL
  have hd1 := hj.hd
  have hrN : r < 2 * k * (2 * k) := by omega
  have hp1_le : caseHJPos juncs (r + 1) ≤ L := caseHJPos_le_coreLen hj hr
  have hstep_pos : caseHJPos juncs r < caseHJPos juncs (r + 1) := by
    have := caseHJPos_strictMono hj (by omega : r < r + 1) hr; omega
  unfold caseHVertBag
  rw [← hL]
  dsimp only
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (List.nodup_range ..).map fun x y h => by omega
  · exact (List.nodup_range ..).map fun x y h => by unfold caseHRayVert at h; omega
  · intro a ha b hb heq
    subst heq
    rw [List.mem_map] at ha hb
    rcases ha with ⟨s1, hs1, rfl⟩
    rcases hb with ⟨s2, hs2, heq⟩
    rw [List.mem_range] at hs1 hs2
    have hbd := (caseHRayVert_bounds (L := L) hrN (by omega : 1 ≤ s2 + 1)
      (by omega : s2 + 1 < d)).1
    omega
  · split_ifs <;> simp
  · intro a ha b hb heq
    subst heq
    split_ifs at hb with hlt
    · rw [List.mem_singleton] at hb
      subst hb
      have hge := caseHMidVert_ge k L d r
      rw [List.mem_append] at ha
      rcases ha with h1 | h2
      · rw [List.mem_map] at h1
        rcases h1 with ⟨s1, hs1, h1e⟩
        rw [List.mem_range] at hs1
        omega
      · rw [List.mem_map] at h2
        rcases h2 with ⟨s2, hs2, h2e⟩
        rw [List.mem_range] at hs2
        have hbd := (caseHRayVert_bounds (L := L) hrN (by omega : 1 ≤ s2 + 1)
          (by omega : s2 + 1 < d)).2
        omega
    · cases hb

private theorem caseHVertBag_disjoint {k d : ℕ} {juncs : List ℕ}
    (hj : CaseHJuncSpec k d juncs) {r₁ r₂ : ℕ}
    (hr₁ : r₁ + 1 < 2 * k * (2 * k)) (hr₂ : r₂ + 1 < 2 * k * (2 * k)) (hne : r₁ ≠ r₂) :
    List.Disjoint (caseHVertBag k d juncs r₁) (caseHVertBag k d juncs r₂) := by
  set L := caseHCoreLen k juncs with hL
  have hd1 := hj.hd
  have hr₁N : r₁ < 2 * k * (2 * k) := by omega
  have hr₂N : r₂ < 2 * k * (2 * k) := by omega
  have hp1_le : caseHJPos juncs (r₁ + 1) ≤ L := caseHJPos_le_coreLen hj hr₁
  have hp2_le : caseHJPos juncs (r₂ + 1) ≤ L := caseHJPos_le_coreLen hj hr₂
  have hdisj_seg : ∀ s1 s2, s1 < caseHJPos juncs (r₁ + 1) - caseHJPos juncs r₁ →
      s2 < caseHJPos juncs (r₂ + 1) - caseHJPos juncs r₂ →
      caseHJPos juncs r₁ + s1 ≠ caseHJPos juncs r₂ + s2 := by
    intro s1 s2 hs1 hs2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : caseHJPos juncs (r₁ + 1) ≤ caseHJPos juncs r₂ := by
        by_cases he : r₁ + 1 = r₂
        · rw [he]
        · have := caseHJPos_strictMono hj (by omega : r₁ + 1 < r₂) hr₂N; omega
      omega
    · have hle : caseHJPos juncs (r₂ + 1) ≤ caseHJPos juncs r₁ := by
        by_cases he : r₂ + 1 = r₁
        · rw [he]
        · have := caseHJPos_strictMono hj (by omega : r₂ + 1 < r₁) hr₁N; omega
      omega
  intro q hq1 hq2
  unfold caseHVertBag at hq1 hq2
  rw [← hL] at hq1 hq2
  simp only [List.mem_append, List.mem_map, List.mem_range] at hq1 hq2
  rcases hq1 with (⟨s1, hs1, rfl⟩ | ⟨s1, hs1, rfl⟩) | hm1 <;>
    rcases hq2 with (⟨s2, hs2, heq⟩ | ⟨s2, hs2, heq⟩) | hm2
  · exact hdisj_seg s1 s2 hs1 hs2 heq.symm
  · have hbd := (caseHRayVert_bounds (L := L) hr₂N (by omega : 1 ≤ s2 + 1)
      (by omega : s2 + 1 < d)).1
    omega
  · split_ifs at hm2 with hlt2
    · rw [List.mem_singleton] at hm2
      have hge := caseHMidVert_ge k L d r₂; omega
    · cases hm2
  · have hbd := (caseHRayVert_bounds (L := L) hr₁N (by omega : 1 ≤ s1 + 1)
      (by omega : s1 + 1 < d)).1
    omega
  · have := caseHRayVert_inj (by omega : 1 ≤ s1 + 1) (by omega : s1 + 1 < d)
      (by omega : 1 ≤ s2 + 1) (by omega : s2 + 1 < d) heq.symm
    exact hne this.1
  · split_ifs at hm2 with hlt2
    · rw [List.mem_singleton] at hm2
      have hbd := (caseHRayVert_bounds (L := L) hr₁N (by omega : 1 ≤ s1 + 1)
        (by omega : s1 + 1 < d)).2
      have hge := caseHMidVert_ge k L d r₂; omega
    · cases hm2
  · split_ifs at hm1 with hlt1
    · rw [List.mem_singleton] at hm1; subst hm1
      have hge := caseHMidVert_ge k L d r₁; omega
    · cases hm1
  · split_ifs at hm1 with hlt1
    · rw [List.mem_singleton] at hm1; subst hm1
      have hge := caseHMidVert_ge k L d r₁
      have hbd := (caseHRayVert_bounds (L := L) hr₂N (by omega : 1 ≤ s2 + 1)
        (by omega : s2 + 1 < d)).2
      omega
    · cases hm1
  · split_ifs at hm1 with hlt1 <;> split_ifs at hm2 with hlt2
    · rw [List.mem_singleton] at hm1 hm2
      have heq := hm1.symm.trans hm2
      rcases (caseHMidVert_eq_iff hj.hk hr₁N hr₂N).mp heq with h | h
      · exact hne h
      · rw [h, chordPartner_invol hj.hk hr₂N] at hlt1; omega
    · cases hm2
    · cases hm1
    · cases hm1

/-- `caseHQCert k d juncs` is a valid `k × k` grid-minor certificate of `caseHQ k d juncs`. -/
public theorem caseHQCert_valid {k d : ℕ} {juncs : List ℕ}
    (hj : CaseHJuncSpec k d juncs) :
    (caseHQCert k d juncs).IsValid := by
  set m := 2 * k with hm
  set N := 2 * k * (2 * k) with hN
  set L := caseHCoreLen k juncs with hL
  have hk := hj.hk
  have hN_eq : m * m = N := rfl
  have hr_lt : ∀ a b c, a < k → b < k → c < 2 →
      hexWallHamVert k (a * m + (2 * b + c)) + 1 < N := by
    intro a b c ha hb hc
    have hlt : hexWallHamVert k (a * m + (2 * b + c)) < k * (2 * k) := by
      rw [hm]; exact hexWallHamVert_row_lt hk ha (by omega : 2 * b + c < 2 * k)
    have hkm : k * (2 * k) + 1 ≤ N := by rw [hN]; nlinarith
    omega
  have hmem_cell : ∀ q a b, (q, (a, b)) ∈ (caseHQCert k d juncs).cell ↔
      a < k ∧ b < k ∧
        (q ∈ caseHVertBag k d juncs (hexWallHamVert k (a * m + 2 * b)) ∨
         q ∈ caseHVertBag k d juncs (hexWallHamVert k (a * m + (2 * b + 1)))) := by
    intro q a b
    unfold caseHQCert
    simp only [List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨a', ha', b', hb', ⟨q', hq', rfl, rfl, rfl⟩ | ⟨q', hq', rfl, rfl, rfl⟩⟩
      · exact ⟨ha', hb', Or.inl hq'⟩
      · exact ⟨ha', hb', Or.inr hq'⟩
    · rintro ⟨ha, hb, hq | hq⟩
      · exact ⟨a, ha, b, hb, Or.inl ⟨q, hq, rfl, rfl, rfl⟩⟩
      · exact ⟨a, ha, b, hb, Or.inr ⟨q, hq, rfl, rfl, rfl⟩⟩
  have hham_inj : ∀ a₁ b₁ c₁ a₂ b₂ c₂,
      a₁ < k → b₁ < k → c₁ < 2 → a₂ < k → b₂ < k → c₂ < 2 →
      hexWallHamVert k (a₁ * m + (2 * b₁ + c₁)) =
        hexWallHamVert k (a₂ * m + (2 * b₂ + c₂)) →
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
    intro a₁ b₁ c₁ a₂ b₂ c₂ ha₁ hb₁ hc₁ ha₂ hb₂ hc₂ heq
    have h1 : a₁ * m + (2 * b₁ + c₁) < N := by
      have : (a₁ + 1) * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
      have : a₁ * m + m = (a₁ + 1) * m := by ring
      omega
    have h2 : a₂ * m + (2 * b₂ + c₂) < N := by
      have : (a₂ + 1) * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
      have : a₂ * m + m = (a₂ + 1) * m := by ring
      omega
    have hu := congrArg (hexWallHamVert k) heq
    rw [hexWallHamVert_invol hk h1, hexWallHamVert_invol hk h2] at hu
    have hm0 : 0 < m := by omega
    have hq := congrArg (· / m) hu
    rw [Nat.mul_comm a₁ m, Nat.mul_comm a₂ m, Nat.mul_add_div hm0, Nat.mul_add_div hm0,
      Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at hq
    have hae : a₁ = a₂ := by omega
    subst hae
    exact ⟨rfl, by omega, by omega⟩
  have hbag_sub_V : ∀ r, r + 1 < N → ∀ q ∈ caseHVertBag k d juncs r,
      q ∈ (caseHQ k d juncs).vertices := by
    intro r hr q hq
    rw [caseHQ_mem_vertices_iff hk]
    unfold caseHVertBag at hq
    simp only [List.mem_append, List.mem_map, List.mem_range] at hq
    have hp1 := caseHJPos_le_coreLen hj hr
    rcases hq with (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | hmid
    · left; omega
    · right; left; exact ⟨r, by omega, s + 1, by omega, by omega, rfl⟩
    · split_ifs at hmid with hlt
      · rw [List.mem_singleton] at hmid; subst hmid
        right; right; exact ⟨r, by omega, rfl⟩
      · cases hmid
  have hbag_reach : ∀ r (hr : r + 1 < N) (Vbag : Set ℕ)
      (hVbag : ∀ q ∈ caseHVertBag k d juncs r, q ∈ Vbag)
      (q : ℕ) (hq : q ∈ caseHVertBag k d juncs r),
        ((caseHQ k d juncs).toSimpleGraph.induce Vbag).Reachable
          ⟨caseHJPos juncs r, hVbag _ (by
            unfold caseHVertBag; simp only [List.mem_append, List.mem_map, List.mem_range]
            left; left; refine ⟨0, ?_, by omega⟩
            have := caseHJPos_strictMono hj (by omega : r < r + 1) hr; omega)⟩
          ⟨q, hVbag q hq⟩ := by
    intro r hr Vbag hVbag q hq
    have hstep_pos : caseHJPos juncs r < caseHJPos juncs (r + 1) := by
      have := caseHJPos_strictMono hj (by omega : r < r + 1) hr; omega
    have hhp : caseHJPos juncs (r + 1) ≤ L := caseHJPos_le_coreLen hj hr
    have hmem_seg : ∀ s, s < caseHJPos juncs (r + 1) - caseHJPos juncs r →
        caseHJPos juncs r + s ∈ caseHVertBag k d juncs r := fun s hs => by
      unfold caseHVertBag; simp only [List.mem_append, List.mem_map, List.mem_range]
      left; left; exact ⟨s, hs, rfl⟩
    have hmem_ray : ∀ s, s < d - 1 →
        caseHRayVert L d r (s + 1) ∈ caseHVertBag k d juncs r := fun s hs => by
      unfold caseHVertBag; simp only [List.mem_append, List.mem_map, List.mem_range]
      left; right; exact ⟨s, hs, rfl⟩
    have hreach_seg : ∀ s (hs : s < caseHJPos juncs (r + 1) - caseHJPos juncs r),
        ((caseHQ k d juncs).toSimpleGraph.induce Vbag).Reachable
          ⟨caseHJPos juncs r, hVbag _ (hmem_seg 0 (by omega))⟩
          ⟨caseHJPos juncs r + s, hVbag _ (hmem_seg s hs)⟩ := by
      intro s
      induction s with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ s ih =>
        intro hs
        refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
        change (caseHQ k d juncs).toSimpleGraph.Adj (caseHJPos juncs r + s)
          (caseHJPos juncs r + (s + 1))
        simpa [Nat.add_assoc] using caseHQ_adj_spine hk (by omega : caseHJPos juncs r + s < L)
    have hreach_ray : ∀ s (hs : s < d - 1),
        ((caseHQ k d juncs).toSimpleGraph.induce Vbag).Reachable
          ⟨caseHJPos juncs r, hVbag _ (hmem_seg 0 (by omega))⟩
          ⟨caseHRayVert L d r (s + 1), hVbag _ (hmem_ray s hs)⟩ := by
      intro s
      induction s with
      | zero =>
        intro hs
        exact SimpleGraph.Adj.reachable (caseHQ_adj_junc_ray hj (by omega) (by omega))
      | succ s ih =>
        intro hs
        refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
        exact caseHQ_adj_ray_step (by omega) (by omega) (by omega : 1 ≤ s + 1) (by omega)
    unfold caseHVertBag at hq
    simp only [List.mem_append, List.mem_map, List.mem_range] at hq
    rcases hq with (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | hmid
    · exact hreach_seg s hs
    · exact hreach_ray s hs
    · split_ifs at hmid with hlt
      · rw [List.mem_singleton] at hmid
        subst hmid
        by_cases hd1 : d = 1
        · exact SimpleGraph.Adj.reachable (caseHQ_adj_junc_mid hj hd1 (by omega))
        · have hd := hj.hd
          refine (hreach_ray (d - 2) (by omega)).trans (SimpleGraph.Adj.reachable ?_)
          have hde : d - 2 + 1 = d - 1 := by omega
          change (caseHQ k d juncs).toSimpleGraph.Adj (caseHRayVert L d r (d - 2 + 1)) _
          rw [hde]
          exact caseHQ_adj_ray_mid (by omega) (by omega)
      · cases hmid
  -- Helper: any edge `{u, w}` of `hexWall k` with Hamiltonian positions `r_u, r_w < N - 1`
  -- connects a vertex of `caseHVertBag r_u` to a vertex of `caseHVertBag r_w`!
  have hedge_bags : ∀ r₁ r₂, r₁ + 1 < N → r₂ + 1 < N →
      (hexWall k).toSimpleGraph.Adj (hexWallHamVert k r₁) (hexWallHamVert k r₂) →
      ∃ q₁ ∈ caseHVertBag k d juncs r₁, ∃ q₂ ∈ caseHVertBag k d juncs r₂,
        (caseHQ k d juncs).toSimpleGraph.Adj q₁ q₂ := by
    intro r₁ r₂ hr₁ hr₂ hadj
    have hd := hj.hd
    have hstep_pos : ∀ r, r + 1 < N → caseHJPos juncs r < caseHJPos juncs (r + 1) := fun r hr => by
      have := caseHJPos_strictMono hj (by omega : r < r + 1) hr; omega
    have hmem_first : ∀ r, r + 1 < N → caseHJPos juncs r ∈ caseHVertBag k d juncs r :=
      fun r hr => by
        unfold caseHVertBag; simp only [List.mem_append, List.mem_map, List.mem_range]
        left; left; exact ⟨0, by have := hstep_pos r hr; omega, by omega⟩
    have hmem_last : ∀ r, r + 1 < N → caseHJPos juncs (r + 1) - 1 ∈ caseHVertBag k d juncs r :=
      fun r hr => by
        unfold caseHVertBag; simp only [List.mem_append, List.mem_map, List.mem_range]
        left; left; exact ⟨caseHJPos juncs (r + 1) - caseHJPos juncs r - 1,
          by have := hstep_pos r hr; omega, by have := hstep_pos r hr; omega⟩
    rcases hexWall_adj_ham_or_chord hk (by omega) (by omega) hadj with h1 | h2 | h3
    · rw [Nat.mod_eq_of_lt hr₁] at h1
      subst h1
      refine ⟨caseHJPos juncs (r₁ + 1) - 1, hmem_last r₁ hr₁,
        caseHJPos juncs (r₁ + 1), hmem_first (r₁ + 1) hr₂, ?_⟩
      have hsp := hstep_pos r₁ hr₁
      have hle := caseHJPos_le_coreLen hj hr₁
      simpa [show caseHJPos juncs (r₁ + 1) - 1 + 1 = caseHJPos juncs (r₁ + 1) by omega] using
        caseHQ_adj_spine (d := d) hk (by omega : caseHJPos juncs (r₁ + 1) - 1 < L)
    · rw [Nat.mod_eq_of_lt hr₂] at h2
      subst h2
      refine ⟨caseHJPos juncs (r₂ + 1), hmem_first (r₂ + 1) hr₁,
        caseHJPos juncs (r₂ + 1) - 1, hmem_last r₂ hr₂, ?_⟩
      have hsp := hstep_pos r₂ hr₂
      have hle := caseHJPos_le_coreLen hj hr₂
      have hadj_sp : (caseHQ k d juncs).toSimpleGraph.Adj
          (caseHJPos juncs (r₂ + 1) - 1) (caseHJPos juncs (r₂ + 1)) := by
        simpa [show caseHJPos juncs (r₂ + 1) - 1 + 1 = caseHJPos juncs (r₂ + 1) by omega] using
          caseHQ_adj_spine (d := d) hk (by omega : caseHJPos juncs (r₂ + 1) - 1 < L)
      exact hadj_sp.symm
    · subst h3
      have hne := (chordPartner_ne hk (by omega : r₁ < N)).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · -- `r₂ = chordPartner k r₁ < r₁`: midpoint is in `r₂`'s bag!
        have hmid_in : caseHMidVert k L d (chordPartner k r₁) ∈
            caseHVertBag k d juncs (chordPartner k r₁) := by
          unfold caseHVertBag
          simp only [List.mem_append, chordPartner_invol hk (by omega : r₁ < N), hlt, ↓reduceIte,
            List.mem_singleton]
          right; rfl
        rw [caseHMidVert_symm hk (by omega : r₁ < N)] at hmid_in
        by_cases hd1 : d = 1
        · exact ⟨caseHJPos juncs r₁, hmem_first r₁ hr₁, caseHMidVert k L d r₁, hmid_in,
            caseHQ_adj_junc_mid hj hd1 (by omega)⟩
        · refine ⟨caseHRayVert L d r₁ (d - 1), ?_, caseHMidVert k L d r₁, hmid_in,
            caseHQ_adj_ray_mid (by omega) (by omega)⟩
          unfold caseHVertBag; simp only [List.mem_append, List.mem_map, List.mem_range]
          left; right; exact ⟨d - 2, by omega, by rw [show d - 2 + 1 = d - 1 by omega]⟩
      · -- `r₁ < chordPartner k r₁`: midpoint is in `r₁`'s bag!
        have hmid_in : caseHMidVert k L d r₁ ∈ caseHVertBag k d juncs r₁ := by
          unfold caseHVertBag
          simp only [List.mem_append, hgt, ↓reduceIte, List.mem_singleton]
          right; rfl
        have hmid_eq := (caseHMidVert_symm (L := L) (d := d) hk (by omega : r₁ < N)).symm
        by_cases hd1 : d = 1
        · refine ⟨caseHMidVert k L d r₁, hmid_in, caseHJPos juncs (chordPartner k r₁),
            hmem_first _ hr₂, ?_⟩
          rw [hmid_eq]
          exact (caseHQ_adj_junc_mid hj hd1 (by omega)).symm
        · refine ⟨caseHMidVert k L d r₁, hmid_in, caseHRayVert L d (chordPartner k r₁) (d - 1),
            ?_, ?_⟩
          · unfold caseHVertBag; simp only [List.mem_append, List.mem_map, List.mem_range]
            left; right; exact ⟨d - 2, by omega, by rw [show d - 2 + 1 = d - 1 by omega]⟩
          · rw [hmid_eq]
            exact (caseHQ_adj_ray_mid (by omega) (by omega)).symm
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `nodup_verts`
    unfold caseHQCert
    dsimp only
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun a ha => ?_, ?_⟩
    · rw [List.mem_range] at ha
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun b hb => ?_, ?_⟩
      · rw [List.mem_range] at hb
        simp only [List.map_append, List.map_map, Function.comp_def, List.map_id']
        rw [List.nodup_append]
        have hr0 : hexWallHamVert k (a * m + 2 * b) + 1 < N := by
          simpa using hr_lt a b 0 ha hb (by omega)
        have hr1 := hr_lt a b 1 ha hb (by omega)
        have hne : hexWallHamVert k (a * m + 2 * b) ≠ hexWallHamVert k (a * m + (2 * b + 1)) :=
          fun h => by have := hham_inj a b 0 a b 1 ha hb (by omega) ha hb (by omega) h; omega
        exact ⟨caseHVertBag_nodup hj hr0, caseHVertBag_nodup hj hr1,
          fun x hx y hy hxy => caseHVertBag_disjoint hj hr0 hr1 hne hx (hxy ▸ hy)⟩
      · exact (List.nodup_range (n := k)).imp_of_mem fun {b₁ b₂} hb1m hb2m hne => by
          have hb1 : b₁ < k := List.mem_range.mp hb1m
          have hb2 : b₂ < k := List.mem_range.mp hb2m
          intro q hq1 hq2
          simp only [List.mem_map, List.mem_append] at hq1 hq2
          rcases hq1 with ⟨p1, ⟨x1, hx1, rfl⟩ | ⟨x1, hx1, rfl⟩, rfl⟩ <;>
            rcases hq2 with ⟨p2, ⟨x2, hx2, rfl⟩ | ⟨x2, hx2, rfl⟩, heq⟩
          all_goals
            dsimp only at heq; subst heq
            first
            | exact caseHVertBag_disjoint hj (by simpa using hr_lt a b₁ 0 ha hb1 (by omega))
                (by simpa using hr_lt a b₂ 0 ha hb2 (by omega)) (fun h => hne
                  (hham_inj a b₁ 0 a b₂ 0 ha hb1 (by omega) ha hb2 (by omega) h).2.1)
                hx1 hx2
            | exact caseHVertBag_disjoint hj (by simpa using hr_lt a b₁ 0 ha hb1 (by omega))
                (hr_lt a b₂ 1 ha hb2 (by omega)) (fun h => hne
                  (hham_inj a b₁ 0 a b₂ 1 ha hb1 (by omega) ha hb2 (by omega) h).2.1)
                hx1 hx2
            | exact caseHVertBag_disjoint hj (hr_lt a b₁ 1 ha hb1 (by omega))
                (by simpa using hr_lt a b₂ 0 ha hb2 (by omega)) (fun h => hne
                  (hham_inj a b₁ 1 a b₂ 0 ha hb1 (by omega) ha hb2 (by omega) h).2.1)
                hx1 hx2
            | exact caseHVertBag_disjoint hj (hr_lt a b₁ 1 ha hb1 (by omega))
                (hr_lt a b₂ 1 ha hb2 (by omega)) (fun h => hne
                  (hham_inj a b₁ 1 a b₂ 1 ha hb1 (by omega) ha hb2 (by omega) h).2.1)
                hx1 hx2
    · refine (List.nodup_range (n := k)).imp_of_mem fun {a₁ a₂} ha1m ha2m hne => ?_
      have ha1 : a₁ < k := List.mem_range.mp ha1m
      have ha2 : a₂ < k := List.mem_range.mp ha2m
      intro q hq1 hq2
      rw [List.mem_map] at hq1 hq2
      rcases hq1 with ⟨p1, hp1, rfl⟩
      rcases hq2 with ⟨p2, hp2, heq⟩
      rw [List.mem_flatMap] at hp1 hp2
      rcases hp1 with ⟨b1, hb1, hp1⟩
      rcases hp2 with ⟨b2, hb2, hp2⟩
      rw [List.mem_range] at hb1 hb2
      simp only [List.mem_append, List.mem_map] at hp1 hp2
      rcases hp1 with ⟨x1, hx1, rfl⟩ | ⟨x1, hx1, rfl⟩ <;>
        rcases hp2 with ⟨x2, hx2, rfl⟩ | ⟨x2, hx2, rfl⟩
      all_goals
        dsimp only at heq; subst heq
        first
        | exact caseHVertBag_disjoint hj (by simpa using hr_lt a₁ b1 0 ha1 hb1 (by omega))
            (by simpa using hr_lt a₂ b2 0 ha2 hb2 (by omega)) (fun h => hne
              (hham_inj a₁ b1 0 a₂ b2 0 ha1 hb1 (by omega) ha2 hb2 (by omega) h).1)
            hx1 hx2
        | exact caseHVertBag_disjoint hj (by simpa using hr_lt a₁ b1 0 ha1 hb1 (by omega))
            (hr_lt a₂ b2 1 ha2 hb2 (by omega)) (fun h => hne
              (hham_inj a₁ b1 0 a₂ b2 1 ha1 hb1 (by omega) ha2 hb2 (by omega) h).1)
            hx1 hx2
        | exact caseHVertBag_disjoint hj (hr_lt a₁ b1 1 ha1 hb1 (by omega))
            (by simpa using hr_lt a₂ b2 0 ha2 hb2 (by omega)) (fun h => hne
              (hham_inj a₁ b1 1 a₂ b2 0 ha1 hb1 (by omega) ha2 hb2 (by omega) h).1)
            hx1 hx2
        | exact caseHVertBag_disjoint hj (hr_lt a₁ b1 1 ha1 hb1 (by omega))
            (hr_lt a₂ b2 1 ha2 hb2 (by omega)) (fun h => hne
              (hham_inj a₁ b1 1 a₂ b2 1 ha1 hb1 (by omega) ha2 hb2 (by omega) h).1)
            hx1 hx2
  · -- `mem_valid`
    intro ⟨q, a, b⟩ hmem
    obtain ⟨ha, hb, hq | hq⟩ := (hmem_cell q a b).mp hmem
    · exact ⟨hbag_sub_V _ (by simpa using hr_lt a b 0 ha hb (by omega)) q hq, ha, hb⟩
    · exact ⟨hbag_sub_V _ (hr_lt a b 1 ha hb (by omega)) q hq, ha, hb⟩
  · -- `cell_nonempty`
    intro a b ha hb
    change a < k at ha; change b < k at hb
    set r0 := hexWallHamVert k (a * m + 2 * b) with hr0_def
    have hr0 : r0 + 1 < N := by simpa [hr0_def] using hr_lt a b 0 ha hb (by omega)
    refine ⟨caseHJPos juncs r0, (hmem_cell _ a b).mpr ⟨ha, hb, Or.inl ?_⟩⟩
    rw [← hr0_def]
    unfold caseHVertBag; simp only [List.mem_append, List.mem_map, List.mem_range]
    left; left
    have hsp := caseHJPos_strictMono hj (by omega : r0 < r0 + 1) hr0
    exact ⟨0, by omega, by omega⟩
  · -- `cell_connected`
    intro a b q₁ q₂ h1 h2 _ _
    obtain ⟨ha, hb, hq1⟩ := (hmem_cell q₁ a b).mp h1
    obtain ⟨_, _, hq2⟩ := (hmem_cell q₂ a b).mp h2
    set r0 := hexWallHamVert k (a * m + 2 * b)
    set r1 := hexWallHamVert k (a * m + (2 * b + 1))
    have hr0 : r0 + 1 < N := by simpa using hr_lt a b 0 ha hb (by omega)
    have hr1 := hr_lt a b 1 ha hb (by omega)
    set Vbag : Set ℕ := {x | (x, (a, b)) ∈ (caseHQCert k d juncs).cell}
    have hV0 : ∀ x ∈ caseHVertBag k d juncs r0, x ∈ Vbag := fun x hx =>
      (hmem_cell x a b).mpr ⟨ha, hb, Or.inl hx⟩
    have hV1 : ∀ x ∈ caseHVertBag k d juncs r1, x ∈ Vbag := fun x hx =>
      (hmem_cell x a b).mpr ⟨ha, hb, Or.inr hx⟩
    have hadj_u01 : (hexWall k).toSimpleGraph.Adj (hexWallHamVert k r0) (hexWallHamVert k r1) := by
      have hu0 : a * m + 2 * b < N := by
        have : (a + 1) * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
        have : a * m + m = (a + 1) * m := by ring
        omega
      have hu1 : a * m + (2 * b + 1) < N := by
        have : (a + 1) * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
        have : a * m + m = (a + 1) * m := by ring
        omega
      rw [hexWallHamVert_invol hk hu0, hexWallHamVert_invol hk hu1, hexWall_adj_iff hk]
      refine ⟨hu0, hu1, Or.inl ?_⟩
      have hm0 : 0 < m := by omega
      have hdiv0 : (a * m + 2 * b) / (2 * k) = a := by
        rw [← hm, Nat.mul_comm a m, Nat.mul_add_div hm0, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hdiv1 : (a * m + (2 * b + 1)) / (2 * k) = a := by
        rw [← hm, Nat.mul_comm a m, Nat.mul_add_div hm0, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod0 : (a * m + 2 * b) % (2 * k) = 2 * b := by
        rw [← hm, Nat.mul_comm a m, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hmod1 : (a * m + (2 * b + 1)) % (2 * k) = 2 * b + 1 := by
        rw [← hm, Nat.mul_comm a m, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hdiv0, hdiv1, hmod0, hmod1]
      exact ⟨rfl, Or.inl (Nat.mod_eq_of_lt (by omega))⟩
    obtain ⟨w0, hw0, w1, hw1, hbridge⟩ := hedge_bags r0 r1 hr0 hr1 hadj_u01
    have hbase : ((caseHQ k d juncs).toSimpleGraph.induce Vbag).Reachable
        ⟨caseHJPos juncs r0, hV0 _ (by
          unfold caseHVertBag; simp only [List.mem_append, List.mem_map, List.mem_range]
          left; left; refine ⟨0, ?_, by omega⟩
          have := caseHJPos_strictMono hj (by omega : r0 < r0 + 1) hr0; omega)⟩
        ⟨caseHJPos juncs r1, hV1 _ (by
          unfold caseHVertBag; simp only [List.mem_append, List.mem_map, List.mem_range]
          left; left; refine ⟨0, ?_, by omega⟩
          have := caseHJPos_strictMono hj (by omega : r1 < r1 + 1) hr1; omega)⟩ :=
      (hbag_reach r0 hr0 Vbag hV0 w0 hw0).trans
        ((SimpleGraph.Adj.reachable (show ((caseHQ k d juncs).toSimpleGraph.induce Vbag).Adj
          ⟨w0, hV0 w0 hw0⟩ ⟨w1, hV1 w1 hw1⟩ from hbridge)).trans
          (hbag_reach r1 hr1 Vbag hV1 w1 hw1).symm)
    have hreach_nat : ((caseHQ k d juncs).toSimpleGraph.induce Vbag).Reachable
        ⟨q₁, h1⟩ ⟨q₂, h2⟩ := by
      rcases hq1 with hq1 | hq1 <;> rcases hq2 with hq2 | hq2
      · exact (hbag_reach r0 hr0 Vbag hV0 q₁ hq1).symm.trans (hbag_reach r0 hr0 Vbag hV0 q₂ hq2)
      · exact (hbag_reach r0 hr0 Vbag hV0 q₁ hq1).symm.trans
          (hbase.trans (hbag_reach r1 hr1 Vbag hV1 q₂ hq2))
      · exact (hbag_reach r1 hr1 Vbag hV1 q₁ hq1).symm.trans
          (hbase.symm.trans (hbag_reach r0 hr0 Vbag hV0 q₂ hq2))
      · exact (hbag_reach r1 hr1 Vbag hV1 q₁ hq1).symm.trans (hbag_reach r1 hr1 Vbag hV1 q₂ hq2)
    have hVbag_sub : ∀ x : Vbag, x.1 ∈ (caseHQ k d juncs).vertices := fun x => by
      have hx := (hmem_cell x.1 a b).mp x.2
      rcases hx.2.2 with h | h
      · exact hbag_sub_V r0 hr0 x.1 h
      · exact hbag_sub_V r1 hr1 x.1 h
    let f : ((caseHQ k d juncs).toSimpleGraph.induce Vbag) →g
        ((caseHQCert k d juncs).pattern.induced.induce
          {v | (v.1, (a, b)) ∈ (caseHQCert k d juncs).cell}) :=
      { toFun := fun x => ⟨⟨x.1, hVbag_sub x⟩, x.2⟩
        map_rel' := fun hadj => hadj }
    exact hreach_nat.map f
  · -- `horiz_adj`: lift from `hexWallCert_valid`!
    intro a b ha hb
    change a < k at ha; change b + 1 < k at hb
    set u1 := a * m + (2 * b + 1)
    set u2 := a * m + 2 * (b + 1)
    have hu1 : u1 < N := by
      have : (a + 1) * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
      have : a * m + m = (a + 1) * m := by ring
      omega
    have hu2 : u2 < N := by
      have : (a + 1) * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
      have : a * m + m = (a + 1) * m := by ring
      omega
    have hadj_hw : (hexWall k).toSimpleGraph.Adj u1 u2 := by
      rw [hexWall_adj_iff hk]
      refine ⟨hu1, hu2, Or.inl ?_⟩
      have hm0 : 0 < m := by omega
      have hdiv1 : u1 / (2 * k) = a := by
        change (a * m + (2 * b + 1)) / (2 * k) = a
        rw [← hm, Nat.mul_comm a m, Nat.mul_add_div hm0, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hdiv2 : u2 / (2 * k) = a := by
        change (a * m + 2 * (b + 1)) / (2 * k) = a
        rw [← hm, Nat.mul_comm a m, Nat.mul_add_div hm0, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod1 : u1 % (2 * k) = 2 * b + 1 := by
        change (a * m + (2 * b + 1)) % (2 * k) = 2 * b + 1
        rw [← hm, Nat.mul_comm a m, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hmod2 : u2 % (2 * k) = 2 * (b + 1) := by
        change (a * m + 2 * (b + 1)) % (2 * k) = 2 * (b + 1)
        rw [← hm, Nat.mul_comm a m, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hdiv1, hdiv2, hmod1, hmod2]
      refine ⟨rfl, Or.inl ?_⟩
      rw [show 2 * b + 1 + 1 = 2 * (b + 1) by omega]
      exact Nat.mod_eq_of_lt (by omega)
    set r1 := hexWallHamVert k u1
    set r2 := hexWallHamVert k u2
    have hr1 := hr_lt a b 1 ha (by omega) (by omega)
    have hr2 : r2 + 1 < N := by simpa using hr_lt a (b + 1) 0 ha hb (by omega)
    have hadj_r : (hexWall k).toSimpleGraph.Adj (hexWallHamVert k r1) (hexWallHamVert k r2) := by
      rw [hexWallHamVert_invol hk hu1, hexWallHamVert_invol hk hu2]; exact hadj_hw
    obtain ⟨q₁, hq₁, q₂, hq₂, hadjq⟩ := hedge_bags r1 r2 hr1 hr2 hadj_r
    exact ⟨q₁, q₂, (hmem_cell q₁ a b).mpr ⟨ha, by omega, Or.inr hq₁⟩,
      (hmem_cell q₂ a (b + 1)).mpr ⟨ha, hb, Or.inl hq₂⟩, hadjq⟩
  · -- `vert_adj`: lift from `hexWallCert_valid`!
    intro a b ha hb
    change a + 1 < k at ha; change b < k at hb
    obtain ⟨u1, u2, h1, h2, hadj_hw⟩ := (hexWallCert_valid hk).2.2.2.2.2.2 a b ha hb
    have hmem_hw : ∀ u x y, (u, (x, y)) ∈ (hexWallCert k).cell →
        u = x * m + 2 * y ∨ u = x * m + (2 * y + 1) := by
      intro u x y hmem
      simp only [hexWallCert_def, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.mem_nil_iff, or_false] at hmem
      rcases hmem with ⟨x', _, y', _, he | he⟩
      · rcases Prod.mk.inj he with ⟨rfl, hxy⟩
        rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
        exact Or.inl rfl
      · rcases Prod.mk.inj he with ⟨rfl, hxy⟩
        rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
        exact Or.inr rfl
    have hu1_or := hmem_hw u1 a b h1
    have hu2_or := hmem_hw u2 (a + 1) b h2
    have hu_lt : ∀ x y c, x < k → y < k → c < 2 → x * m + (2 * y + c) < N := by
      intro x y c hx hy hc
      have : (x + 1) * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
      have : x * m + m = (x + 1) * m := by ring
      omega
    rcases hu1_or with rfl | rfl <;> rcases hu2_or with rfl | rfl
    · have hr1 := hr_lt a b 0 (by omega) hb (by omega)
      have hr2 := hr_lt (a + 1) b 0 ha hb (by omega)
      have hadj_r : (hexWall k).toSimpleGraph.Adj
          (hexWallHamVert k (hexWallHamVert k (a * m + 2 * b)))
          (hexWallHamVert k (hexWallHamVert k ((a + 1) * m + 2 * b))) := by
        rw [hexWallHamVert_invol hk (by simpa using hu_lt a b 0 (by omega) hb (by omega)),
          hexWallHamVert_invol hk (by simpa using hu_lt (a + 1) b 0 ha hb (by omega))]
        exact hadj_hw
      obtain ⟨q₁, hq₁, q₂, hq₂, hadjq⟩ := hedge_bags _ _ hr1 hr2 hadj_r
      exact ⟨q₁, q₂, (hmem_cell q₁ a b).mpr ⟨by omega, hb, Or.inl hq₁⟩,
        (hmem_cell q₂ (a + 1) b).mpr ⟨ha, hb, Or.inl hq₂⟩, hadjq⟩
    · have hr1 := hr_lt a b 0 (by omega) hb (by omega)
      have hr2 := hr_lt (a + 1) b 1 ha hb (by omega)
      have hadj_r : (hexWall k).toSimpleGraph.Adj
          (hexWallHamVert k (hexWallHamVert k (a * m + 2 * b)))
          (hexWallHamVert k (hexWallHamVert k ((a + 1) * m + (2 * b + 1)))) := by
        rw [hexWallHamVert_invol hk (by simpa using hu_lt a b 0 (by omega) hb (by omega)),
          hexWallHamVert_invol hk (hu_lt (a + 1) b 1 ha hb (by omega))]
        exact hadj_hw
      obtain ⟨q₁, hq₁, q₂, hq₂, hadjq⟩ := hedge_bags _ _ hr1 hr2 hadj_r
      exact ⟨q₁, q₂, (hmem_cell q₁ a b).mpr ⟨by omega, hb, Or.inl hq₁⟩,
        (hmem_cell q₂ (a + 1) b).mpr ⟨ha, hb, Or.inr hq₂⟩, hadjq⟩
    · have hr1 := hr_lt a b 1 (by omega) hb (by omega)
      have hr2 := hr_lt (a + 1) b 0 ha hb (by omega)
      have hadj_r : (hexWall k).toSimpleGraph.Adj
          (hexWallHamVert k (hexWallHamVert k (a * m + (2 * b + 1))))
          (hexWallHamVert k (hexWallHamVert k ((a + 1) * m + 2 * b))) := by
        rw [hexWallHamVert_invol hk (hu_lt a b 1 (by omega) hb (by omega)),
          hexWallHamVert_invol hk (by simpa using hu_lt (a + 1) b 0 ha hb (by omega))]
        exact hadj_hw
      obtain ⟨q₁, hq₁, q₂, hq₂, hadjq⟩ := hedge_bags _ _ hr1 hr2 hadj_r
      exact ⟨q₁, q₂, (hmem_cell q₁ a b).mpr ⟨by omega, hb, Or.inr hq₁⟩,
        (hmem_cell q₂ (a + 1) b).mpr ⟨ha, hb, Or.inl hq₂⟩, hadjq⟩
    · have hr1 := hr_lt a b 1 (by omega) hb (by omega)
      have hr2 := hr_lt (a + 1) b 1 ha hb (by omega)
      have hadj_r : (hexWall k).toSimpleGraph.Adj
          (hexWallHamVert k (hexWallHamVert k (a * m + (2 * b + 1))))
          (hexWallHamVert k (hexWallHamVert k ((a + 1) * m + (2 * b + 1)))) := by
        rw [hexWallHamVert_invol hk (hu_lt a b 1 (by omega) hb (by omega)),
          hexWallHamVert_invol hk (hu_lt (a + 1) b 1 ha hb (by omega))]
        exact hadj_hw
      obtain ⟨q₁, hq₁, q₂, hq₂, hadjq⟩ := hedge_bags _ _ hr1 hr2 hadj_r
      exact ⟨q₁, q₂, (hmem_cell q₁ a b).mpr ⟨by omega, hb, Or.inr hq₁⟩,
        (hmem_cell q₂ (a + 1) b).mpr ⟨ha, hb, Or.inr hq₂⟩, hadjq⟩

end CaseHGraph

/-! ### 3. Core Map `caseHCoreMap` and Computable Finder `findCaseH` -/

section CaseHFinder

/-- Core vertex map `γ : C(H) → V(caseHQ k d juncs)` (`def:gamma_caseH`) as an association list:
spine vertices `path[i_0 + p] ↦ p` (`0 ≤ p ≤ L`) followed by ray tail vertices
`rays[r][s + 1] ↦ caseHRayImg k L d r s` (`0 ≤ r < N`, `0 ≤ s < d`). -/
@[expose]
public def caseHCoreMap (k d : ℕ) (path juncs : List ℕ) (rays : List (List ℕ)) :
    List (ℕ × ℕ) :=
  let N := 2 * k * (2 * k)
  let L := caseHCoreLen k juncs
  let i0 := juncs.getD 0 0
  let spineMap := (List.range (L + 1)).map fun p => (path.getD (i0 + p) 0, p)
  let rayMap := (List.range N).flatMap fun r =>
    let ray := rays.getD r []
    (List.range d).map fun s => (ray.getD (s + 1) 0, caseHRayImg k L d r s)
  spineMap ++ rayMap

public theorem caseHCoreMap_def (k d : ℕ) (path juncs : List ℕ) (rays : List (List ℕ)) :
    caseHCoreMap k d path juncs rays = (
      let N := 2 * k * (2 * k)
      let L := caseHCoreLen k juncs
      let i0 := juncs.getD 0 0
      let spineMap := (List.range (L + 1)).map fun p => (path.getD (i0 + p) 0, p)
      let rayMap := (List.range N).flatMap fun r =>
        let ray := rays.getD r []
        (List.range d).map fun s => (ray.getD (s + 1) 0, caseHRayImg k L d r s)
      spineMap ++ rayMap) := rfl

/-- Boolean test: does interior vertex `path[idx]` have an off-path ray of length exactly `d`?
Returns `some ray` if so. -/
@[expose]
public def offPathRayLen (T : Graph) (d : ℕ) (path : List ℕ) (idx : ℕ) : Option (List ℕ) :=
  let x := path.getD idx 0
  let xPrev := path.getD (idx - 1) 0
  let xNext := path.getD (idx + 1) 0
  (treeNbrs T x).findSome? fun w =>
    if w ≠ xPrev ∧ w ≠ xNext then
      match rayEndLen T x w with
      | some r => if r.length = d + 1 then some r else none
      | none => none
    else none

public theorem offPathRayLen_def (T : Graph) (d : ℕ) (path : List ℕ) (idx : ℕ) :
    offPathRayLen T d path idx = (
      let x := path.getD idx 0
      let xPrev := path.getD (idx - 1) 0
      let xNext := path.getD (idx + 1) 0
      (treeNbrs T x).findSome? fun w =>
        if w ≠ xPrev ∧ w ≠ xNext then
          match rayEndLen T x w with
          | some r => if r.length = d + 1 then some r else none
          | none => none
        else none) := rfl

/-- Boolean test: does `path` (`length ≥ 3`) satisfy the interior condition of a `hal`-gadget
of order `d`? -/
@[expose]
public def isHalPathBool (T : Graph) (d : ℕ) (path : List ℕ) : Bool :=
  (List.range path.length).all fun idx =>
    if 0 < idx ∧ idx + 1 < path.length then
      let x := path.getD idx 0
      let xPrev := path.getD (idx - 1) 0
      let xNext := path.getD (idx + 1) 0
      let nbrs := treeNbrs T x
      decide (nbrs.length = 2) ||
        (decide (3 ≤ nbrs.length) &&
          nbrs.all fun w =>
            decide (w = xPrev ∨ w = xNext) ||
              match rayEndLen T x w with
              | some r => decide (r.length ≤ d + 1)
              | none => false)
    else true

public theorem isHalPathBool_def (T : Graph) (d : ℕ) (path : List ℕ) :
    isHalPathBool T d path = (
      (List.range path.length).all fun idx =>
        if 0 < idx ∧ idx + 1 < path.length then
          let x := path.getD idx 0
          let xPrev := path.getD (idx - 1) 0
          let xNext := path.getD (idx + 1) 0
          let nbrs := treeNbrs T x
          decide (nbrs.length = 2) ||
            (decide (3 ≤ nbrs.length) &&
              nbrs.all fun w =>
                decide (w = xPrev ∨ w = xNext) ||
                  match rayEndLen T x w with
                  | some r => decide (r.length ≤ d + 1)
                  | none => false)
        else true) := rfl

/-- Greedily collect `cnt` strictly increasing junction indices `> prev + 2 * d` and `< iEnd`
along `path`, each carrying an off-path ray of length `d`. -/
@[expose]
public def greedyJuncsStep (T : Graph) (d : ℕ) (path : List ℕ) (iEnd : ℕ)
    (acc : Option (List ℕ)) : Option (List ℕ) :=
  match acc with
  | none => none
  | some js =>
    let prev := js.getD (js.length - 1) 0
    match (List.range iEnd).find? fun j =>
        decide (prev + 2 * d < j) && (offPathRayLen T d path j).isSome with
    | some j => some (js ++ [j])
    | none => none

public theorem greedyJuncsStep_def (T : Graph) (d : ℕ) (path : List ℕ) (iEnd : ℕ)
    (acc : Option (List ℕ)) :
    greedyJuncsStep T d path iEnd acc = (
      match acc with
      | none => none
      | some js =>
        let prev := js.getD (js.length - 1) 0
        match (List.range iEnd).find? fun j =>
            decide (prev + 2 * d < j) && (offPathRayLen T d path j).isSome with
        | some j => some (js ++ [j])
        | none => none) := rfl

/-- Given a `hal`-gadget path `path` of order `d` and target endpoints `iStart < iEnd`, greedily
construct a length-`N` junction list `[iStart, j_1, ..., j_{N-2}, iEnd]` if possible. -/
@[expose]
public def tryJuncWindow (k d : ℕ) (T : Graph) (path : List ℕ) (iStart iEnd : ℕ) :
    Option (GridMinorCert × List (ℕ × ℕ)) :=
  let N := 2 * k * (2 * k)
  if decide (2 * d < iStart ∧ iStart < iEnd ∧ iEnd + 2 * d + 1 < path.length) &&
      !(isForkBool T (path.getD iStart 0)) && !(isForkBool T (path.getD iEnd 0)) &&
      (offPathRayLen T d path iStart).isSome && (offPathRayLen T d path iEnd).isSome then
    match (greedyJuncsStep T d path iEnd)^[N - 2] (some [iStart]) with
    | some js =>
      let last := js.getD (js.length - 1) 0
      if decide (last + 2 * d < iEnd) then
        let juncs := js ++ [iEnd]
        let rays := juncs.map fun j => (offPathRayLen T d path j).getD []
        some (caseHQCert k d juncs, caseHCoreMap k d path juncs rays)
      else none
    | none => none
  else none

public theorem tryJuncWindow_def (k d : ℕ) (T : Graph) (path : List ℕ) (iStart iEnd : ℕ) :
    tryJuncWindow k d T path iStart iEnd = (
      let N := 2 * k * (2 * k)
      if decide (2 * d < iStart ∧ iStart < iEnd ∧ iEnd + 2 * d + 1 < path.length) &&
          !(isForkBool T (path.getD iStart 0)) && !(isForkBool T (path.getD iEnd 0)) &&
          (offPathRayLen T d path iStart).isSome && (offPathRayLen T d path iEnd).isSome then
        match (greedyJuncsStep T d path iEnd)^[N - 2] (some [iStart]) with
        | some js =>
          let last := js.getD (js.length - 1) 0
          if decide (last + 2 * d < iEnd) then
            let juncs := js ++ [iEnd]
            let rays := juncs.map fun j => (offPathRayLen T d path j).getD []
            some (caseHQCert k d juncs, caseHCoreMap k d path juncs rays)
          else none
        | none => none
      else none) := rfl

/-- Computable finder for Section 4.1 (`lem:TreeHardnessCaseH`): given `(k, T)` with `k ≥ 2`,
searches for a closed strong `hal`-gadget of some order `1 ≤ d ≤ |V(T)|` with `N = (2k)^2`
junctions and returns `(caseHQCert k d juncs, caseHCoreMap k d path juncs rays)`. -/
@[expose]
public def findCaseH (p : ℕ × Graph) : Option (GridMinorCert × List (ℕ × ℕ)) :=
  let k := p.1
  let T := p.2
  if decide (2 ≤ k) then
    let vs := graphVerts T
    (List.range (vs.length + 1)).findSome? fun d =>
      if decide (1 ≤ d) then
        vs.findSome? fun u =>
          vs.findSome? fun v =>
            match treePath T u v with
            | some path =>
              if isHalPathBool T d path then
                (List.range path.length).findSome? fun iStart =>
                  (List.range path.length).findSome? fun iEnd =>
                    tryJuncWindow k d T path iStart iEnd
              else none
            | none => none
      else none
  else none

public theorem findCaseH_def (p : ℕ × Graph) :
    findCaseH p = (
      let k := p.1
      let T := p.2
      if decide (2 ≤ k) then
        let vs := graphVerts T
        (List.range (vs.length + 1)).findSome? fun d =>
          if decide (1 ≤ d) then
            vs.findSome? fun u =>
              vs.findSome? fun v =>
                match treePath T u v with
                | some path =>
                  if isHalPathBool T d path then
                    (List.range path.length).findSome? fun iStart =>
                      (List.range path.length).findSome? fun iEnd =>
                        tryJuncWindow k d T path iStart iEnd
                  else none
                | none => none
          else none
      else none) := rfl

end CaseHFinder

end Papers.arxiv_2301_01696
