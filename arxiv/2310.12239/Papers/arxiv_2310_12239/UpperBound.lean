module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsvi Kopelowitz, Ariel Korin, Liam Roditty,
   "On the Space Usage of Approximate Distance Oracles with Sub-2 Stretch", arXiv:2310.12239,
   https://arxiv.org/abs/2310.12239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12239.FKSDictionary
public import Papers.arxiv_2310_12239.NewADO
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Upper Bounds: Cell-Probe Compilation, Lemma 4.3, and Theorem 1.4

This module compiles the Section 4.1 approximate distance oracle
(`Papers.arxiv_2310_12239.NewADO`) into a genuine constant-query-time, `O(log n)`-word-size static
cell-probe data structure via `fksBuild` / `fksLookup`, handling both connected and disconnected
graphs via component decomposition, and proves Lemma 4.3 (`tho:main_1`) and Theorem 1.4
(`thm:main_degree`) of `arXiv:2310.12239`.

## Main definitions

- `Papers.arxiv_2310_12239.adoStoredCap`, `adoSpace`, `adoWordBits`, `adoQueryTime`,
  `adoQueryTree`, `newADODS`: static cell-probe compilation of the Section 4 ADO.

## Main results

- `Papers.arxiv_2310_12239.adoSpace_le`: space bound
  `adoSpace n α cHat ≤ 320 * cHat * n^{5/3 + α} * (log₂ n + 1)`.
- `Papers.arxiv_2310_12239.lemma_ado_tradeoff`: **Lemma 4.3** (`tho:main_1`, `main.tex:600-602`).
- `Papers.arxiv_2310_12239.thm_main_degree_explicit_const`,
  `Papers.arxiv_2310_12239.thm_main_degree`: **Theorem 1.4** (`thm:main_degree`,
  `main.tex:230-232, 623-625`), proving the $\tilde{O}(c^k n^{2 - k\varepsilon/3})$-space
  $(2, 1 - k)$-stretch ADO for all (connected or disconnected) unweighted undirected graphs with
  $\Delta_G \le c n^{1/k - \varepsilon}$.
-/

public section

namespace Papers.arxiv_2310_12239

open SimpleGraph Finset Cslib.CellProbe

private theorem eval_fksLookup_bind {U M w : ℕ} {α : Type} (k : Fin U)
    (cont : Option ℕ → ProbeTree (8 * M + 3) w α) (m : Mem (8 * M + 3) w) :
    (fksLookup U M w k >>= cont).eval m = (cont ((fksLookup U M w k).eval m)).eval m := by
  rw [ProbeTree.eval_bind, fksLookup_nextMem]

/-- Upper bound on the number of keys stored in the unified FKS dictionary for `n`-vertex graphs. -/
noncomputable def adoStoredCap (n : ℕ) (α cHat : ℝ) : ℕ :=
  min (n * n + 3 * n)
    (Nat.ceil (35 * cHat * (n : ℝ) ^ (5 / 3 + α)) * (Nat.log 2 n + 1) + 3 * n)

/-- Cell count of the compiled static cell-probe ADO (`8 * M + 3` cells). -/
@[expose] noncomputable def adoSpace (n : ℕ) (α cHat : ℝ) : ℕ :=
  8 * adoStoredCap n α cHat + 3

/-- Word width in bits (`O(log n)`): `2 * Nat.log 2 n + 14`. -/
def adoWordBits (n : ℕ) : ℕ :=
  2 * Nat.log 2 n + 14

/-- Constant worst-case cell-probe query time (`90` probes). -/
def adoQueryTime : ℕ := 90

theorem adoWordBits_bound : ∀ n, adoWordBits n ≤ 14 * (Nat.log 2 n + 1) := by
  intro n
  unfold adoWordBits
  omega

/-- Key encoding for vertex-pair distances `(u, v) ↦ u * n + v` inside `Fin (n * n + 3 * n)`. -/
private def pairKey {n : ℕ} (u v : Fin n) : Fin (n * n + 3 * n) :=
  ⟨u.1 * n + v.1, by
    have h1 : (u.1 + 1) * n ≤ n * n := Nat.mul_le_mul_right n u.2
    have h2 : u.1 * n + n = (u.1 + 1) * n := by ring
    omega⟩

/-- Key encoding for per-vertex metadata slot `r ∈ {0, 1, 2}`: `n * n + 3 * v + r`. -/
private def metaKey {n : ℕ} (v : Fin n) (r : Fin 3) : Fin (n * n + 3 * n) :=
  ⟨n * n + 3 * v.1 + r.1, by omega⟩

private theorem pairKey_lt {n : ℕ} (u v : Fin n) : (pairKey u v).1 < n * n := by
  dsimp only [pairKey]
  have h1 : (u.1 + 1) * n ≤ n * n := Nat.mul_le_mul_right n u.2
  have h2 : u.1 * n + n = (u.1 + 1) * n := by ring
  omega

/-- Uniform cell-probe query tree for the compiled ADO (`≤ 90` probes, independent of `G`). -/
noncomputable def adoQueryTree (n M w : ℕ) (q : Fin n × Fin n) :
    ProbeTree (8 * M + 3) w (Option ℕ) :=
  let u := q.1
  let v := q.2
  let U := n * n + 3 * n
  if u = v then pure (some 0)
  else
    fksLookup U M w (metaKey u 0) >>= fun ocu =>
    fksLookup U M w (metaKey v 0) >>= fun ocv =>
    match ocu, ocv with
    | some cu, some cv =>
      if cu ≠ cv then pure none
      else
        fksLookup U M w (pairKey u v) >>= fun od1 =>
        match od1 with
        | some d => pure (some d)
        | none =>
          fksLookup U M w (pairKey v u) >>= fun od2 =>
          match od2 with
          | some d => pure (some d)
          | none =>
            fksLookup U M w (metaKey u 1) >>= fun opu =>
            fksLookup U M w (metaKey u 2) >>= fun odu =>
            fksLookup U M w (metaKey v 1) >>= fun opv =>
            fksLookup U M w (metaKey v 2) >>= fun odv =>
            match opu, odu, opv, odv with
            | some pu, some du, some pv, some dv =>
              if hpu : pu < n then
                if hpv : pv < n then
                  fksLookup U M w (pairKey v ⟨pu, hpu⟩) >>= fun odpuv =>
                  fksLookup U M w (pairKey u ⟨pv, hpv⟩) >>= fun odupv =>
                  match odpuv, odupv with
                  | some dpuv, some dupv => pure (some (min (du + dpuv) (dv + dupv)))
                  | _, _ => pure none
                else pure none
              else pure none
            | _, _, _, _ => pure none
    | _, _ => pure none

private theorem adoQueryTree_depth_le (n M w : ℕ) (q : Fin n × Fin n) :
    (adoQueryTree n M w q).depth ≤ adoQueryTime := by
  unfold adoQueryTree adoQueryTime
  dsimp only
  have hstep : ∀ (d : ℕ) {α : Type} (k : Fin (n * n + 3 * n))
      (cont : Option ℕ → ProbeTree (8 * M + 3) w α),
      (∀ o, (cont o).depth ≤ d) →
      (fksLookup (n * n + 3 * n) M w k >>= cont).depth ≤ d + 9 := by
    intro d α k cont hc
    have h1 := ProbeTree.depth_bind_le (fksLookup (n * n + 3 * n) M w k) cont hc
    have h2 := fksLookup_depth_le (n * n + 3 * n) M w k
    omega
  split_ifs
  · simp
  · refine (hstep 81 _ _ fun ocu => hstep 72 _ _ fun ocv => ?_).trans (by omega)
    cases ocu with
    | none => simp
    | some cu =>
      cases ocv with
      | none => simp
      | some cv =>
        dsimp only
        split_ifs
        · simp
        · refine (hstep 63 _ _ fun od1 => ?_).trans (by omega)
          cases od1 with
          | some d => simp
          | none =>
            refine (hstep 54 _ _ fun od2 => ?_).trans (by omega)
            cases od2 with
            | some d => simp
            | none =>
              refine (hstep 45 _ _ fun opu => hstep 36 _ _ fun odu =>
                hstep 27 _ _ fun opv => hstep 18 _ _ fun odv => ?_).trans (by omega)
              cases opu with
              | none => simp
              | some pu =>
                cases odu with
                | none => simp
                | some du =>
                  cases opv with
                  | none => simp
                  | some pv =>
                    cases odv with
                    | none => simp
                    | some dv =>
                      dsimp only
                      split_ifs
                      · refine (hstep 9 _ _ fun odpuv => hstep 0 _ _ fun odupv => ?_).trans
                          (by omega)
                        cases odpuv with
                        | none => simp
                        | some dpuv =>
                          cases odupv with
                          | none => simp
                          | some dupv => simp
                      · simp
                      · simp

private theorem adoWordBits_bounds (n : ℕ) (α cHat : ℝ) :
    fksPrime (n * n + 3 * n) < 2 ^ adoWordBits n ∧
    8 * adoStoredCap n α cHat + 3 < 2 ^ adoWordBits n ∧
    n < 2 ^ adoWordBits n := by
  have hM : adoStoredCap n α cHat ≤ n * n + 3 * n := Nat.min_le_left _ _
  have hp : fksPrime (n * n + 3 * n) ≤ 2 * max 2 (n * n + 3 * n + 1) :=
    fksPrime_le (n * n + 3 * n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [adoWordBits, Nat.log_zero_right, mul_zero, zero_add] at hp ⊢
    omega
  · have hpow_gt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    set L := 2 ^ Nat.log 2 n
    have hL_pos : 1 ≤ L := Nat.one_le_two_pow
    have hn_lt : n < 2 * L := by
      have : 2 ^ (Nat.log 2 n + 1) = 2 * L := by rw [Nat.pow_succ]; ring
      omega
    have h2w : 2 ^ adoWordBits n = 16384 * (L * L) := by
      unfold adoWordBits
      rw [Nat.pow_add, Nat.pow_mul]
      have hsq : (2 ^ 2) ^ Nat.log 2 n = L * L := by
        rw [show (2 ^ 2 : ℕ) = 2 * 2 by rfl, Nat.mul_pow]
      rw [hsq]
      ring
    have hnn : n * n < 4 * (L * L) := by nlinarith
    have h3n : 3 * n < 6 * (L * L) := by nlinarith
    have hLL : 1 ≤ L * L := Nat.mul_pos hL_pos hL_pos
    rw [h2w]
    refine ⟨?_, ?_, ?_⟩
    · have : max 2 (n * n + 3 * n + 1) ≤ n * n + 3 * n + 2 := max_le (by omega) (by omega)
      omega
    · omega
    · nlinarith

/-! ### Component decomposition and per-component Thorup–Zwick hitting sets -/

private noncomputable def compFinset {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (G.Reachable v)

private theorem mem_compFinset_iff {n : ℕ} {G : SimpleGraph (Fin n)} {v u : Fin n} :
    u ∈ compFinset G v ↔ G.Reachable v u := by
  classical
  simp [compFinset]

private theorem self_mem_compFinset {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    v ∈ compFinset G v :=
  mem_compFinset_iff.mpr (SimpleGraph.Reachable.refl v)

private theorem compFinset_eq_of_reachable {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (h : G.Reachable u v) : compFinset G u = compFinset G v := by
  ext w
  rw [mem_compFinset_iff, mem_compFinset_iff]
  exact ⟨fun huw => h.symm.trans huw, fun hvw => h.trans hvw⟩

private noncomputable def compRep {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Fin n :=
  (compFinset G v).min' ⟨v, self_mem_compFinset G v⟩

private theorem compRep_eq_iff_reachable {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} :
    compRep G u = compRep G v ↔ G.Reachable u v := by
  constructor
  · intro h
    have hu : compRep G u ∈ compFinset G u := Finset.min'_mem _ _
    have hv : compRep G v ∈ compFinset G v := Finset.min'_mem _ _
    rw [mem_compFinset_iff] at hu hv
    rw [h] at hu
    exact hu.trans hv.symm
  · intro h
    simp only [compRep, compFinset_eq_of_reachable h]

private theorem connected_induce_compFinset {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (G.induce (compFinset G v : Set (Fin n))).Connected := by
  have _ : Nonempty ↥(compFinset G v : Set (Fin n)) := ⟨⟨v, self_mem_compFinset G v⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  have hr : G.Reachable a.1 b.1 :=
    (mem_compFinset_iff.mp a.2).symm.trans (mem_compFinset_iff.mp b.2)
  obtain ⟨p⟩ := hr
  have hmem : ∀ x ∈ p.support, x ∈ (compFinset G v : Set (Fin n)) := by
    intro x hx
    exact mem_compFinset_iff.mpr
      ((mem_compFinset_iff.mp a.2).trans (p.reachable_of_mem_support p.start_mem_support hx))
  exact ⟨p.induce (compFinset G v : Set (Fin n)) hmem⟩

private theorem dist_induce_compFinset {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (a b : ↥(compFinset G v : Set (Fin n))) :
    (G.induce (compFinset G v : Set (Fin n))).dist a b = G.dist a.1 b.1 := by
  have hconn_C := connected_induce_compFinset G v
  have hr_G : G.Reachable a.1 b.1 :=
    (mem_compFinset_iff.mp a.2).symm.trans (mem_compFinset_iff.mp b.2)
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := hr_G.exists_walk_length_eq_dist
    have hmem : ∀ x ∈ p.support, x ∈ (compFinset G v : Set (Fin n)) := by
      intro x hx
      exact mem_compFinset_iff.mpr
        ((mem_compFinset_iff.mp a.2).trans (p.reachable_of_mem_support p.start_mem_support hx))
    calc (G.induce (compFinset G v : Set (Fin n))).dist a b
        ≤ (p.induce (compFinset G v : Set (Fin n)) hmem).length := SimpleGraph.dist_le _
      _ = p.length := SimpleGraph.Walk.length_induce hmem
      _ = G.dist a.1 b.1 := hp
  · have hmono : G.edist a.1 b.1 ≤ (G.induce (compFinset G v : Set (Fin n))).edist a b :=
      (SimpleGraph.Embedding.induce (G := G) _).toHom.edist_le a b
    rw [← hr_G.coe_dist_eq_edist, ← (hconn_C a b).coe_dist_eq_edist] at hmono
    exact_mod_cast hmono

private theorem dist_lt_card {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (hr : G.Reachable u v) : G.dist u v < n := by
  obtain ⟨p⟩ := hr
  have h1 : G.dist u v ≤ p.toPath.1.length := SimpleGraph.dist_le p.toPath.1
  have h2 : p.toPath.1.length < Fintype.card (Fin n) := p.toPath.2.length_lt
  rw [Fintype.card_fin] at h2
  exact lt_of_le_of_lt h1 h2

@[instance_reducible]
private def compOrd {n : ℕ} (C : Finset (Fin n)) : LinearOrder ↥(C : Set (Fin n)) :=
  LinearOrder.lift' Subtype.val Subtype.val_injective

private theorem compHitSet_exists {n : ℕ} (G : SimpleGraph (Fin n)) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 3) (C : Finset (Fin n))
    (hbig : ⌊(n : ℝ) ^ (2 / 3 + α)⌋₊ < C.card) :
    ∃ A : Finset ↥(C : Set (Fin n)), A.Nonempty ∧
      A.card ≤ 3 * ⌊(n : ℝ) ^ (2 / 3 + α)⌋₊ * (Nat.log 2 n + 1) ∧
      (∀ v, ((bunch (G.induce (C : Set (Fin n))) A v).card : ℝ) ≤
        4 * (n : ℝ) ^ (1 / 3 - α)) ∧
      (∀ w, ((cluster (G.induce (C : Set (Fin n))) A w).card : ℝ) ≤
        4 * (n : ℝ) ^ (1 / 3 - α)) := by
  have hC_pos : 0 < C.card := Nat.lt_of_le_of_lt (Nat.zero_le _) hbig
  have hC_ne : C.Nonempty := Finset.card_pos.mp hC_pos
  have _ : Nonempty ↥(C : Set (Fin n)) := ⟨⟨hC_ne.choose, hC_ne.choose_spec⟩⟩
  have hC_le_n : C.card ≤ n := by simpa using Finset.card_le_univ C
  have hn_pos : 1 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hdenom_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 - α) := Real.one_le_rpow hn1 (by linarith)
  have hdenom_pos : (0 : ℝ) < (n : ℝ) ^ (1 / 3 - α) := by linarith
  have hC_gt_r : (n : ℝ) ^ (2 / 3 + α) < (C.card : ℝ) := by
    have hlt : (n : ℝ) ^ (2 / 3 + α) < (⌊(n : ℝ) ^ (2 / 3 + α)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hle : ((⌊(n : ℝ) ^ (2 / 3 + α)⌋₊ + 1 : ℕ) : ℝ) ≤ (C.card : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hbig)
    push_cast at hle
    linarith
  have hpow_le : (n : ℝ) ^ (1 / 3 - α) ≤ (n : ℝ) ^ (2 / 3 + α) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  set s := (C.card : ℝ) / (n : ℝ) ^ (1 / 3 - α)
  have hs1 : 1 ≤ s := by
    rw [le_div_iff₀ hdenom_pos]
    linarith
  have hsn : s ≤ (Fintype.card ↥(C : Set (Fin n)) : ℝ) := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]
    exact div_le_self (Nat.cast_nonneg _) hdenom_ge1
  obtain ⟨A, hAne, hAcard, hB, hC⟩ :=
    exists_thorupZwick_hittingSet (G.induce (C : Set (Fin n))) (compOrd C) hs1 hsn
  have hcard_coe : Fintype.card ↥(C : Set (Fin n)) = C.card := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]
  rw [hcard_coe] at hAcard hB hC
  have hs_le_pow : s ≤ (n : ℝ) ^ (2 / 3 + α) := by
    have hmul : (n : ℝ) ^ (2 / 3 + α) * (n : ℝ) ^ (1 / 3 - α) = (n : ℝ) := by
      rw [← Real.rpow_add hn_rpos]
      ring_nf
      exact Real.rpow_one _
    rw [div_le_iff₀ hdenom_pos, hmul]
    exact_mod_cast hC_le_n
  have hfl_le : ⌊s⌋₊ ≤ ⌊(n : ℝ) ^ (2 / 3 + α)⌋₊ := Nat.floor_mono hs_le_pow
  have hlog_le : Nat.log 2 C.card ≤ Nat.log 2 n := Nat.log_mono_right hC_le_n
  have hAcard' : A.card ≤ 3 * ⌊(n : ℝ) ^ (2 / 3 + α)⌋₊ * (Nat.log 2 n + 1) := by
    calc A.card ≤ 3 * ⌊s⌋₊ * (Nat.log 2 C.card + 1) := hAcard
      _ ≤ 3 * ⌊(n : ℝ) ^ (2 / 3 + α)⌋₊ * (Nat.log 2 n + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 3 hfl_le) (Nat.add_le_add_right hlog_le 1)
  have hdiv_eq : 4 * (C.card : ℝ) / s = 4 * (n : ℝ) ^ (1 / 3 - α) := by
    have hC_rpos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hC_pos
    dsimp only [s]
    field_simp [hC_rpos.ne', hdenom_pos.ne']
  rw [hdiv_eq] at hB hC
  exact ⟨A, hAne, hAcard', hB, hC⟩

private noncomputable def compHitSet {n : ℕ} (G : SimpleGraph (Fin n)) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 3) (C : Finset (Fin n))
    (hbig : ⌊(n : ℝ) ^ (2 / 3 + α)⌋₊ < C.card) : Finset ↥(C : Set (Fin n)) :=
  (compHitSet_exists G hα0 hα1 C hbig).choose

private theorem compHitSet_spec {n : ℕ} (G : SimpleGraph (Fin n)) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 3) (C : Finset (Fin n))
    (hbig : ⌊(n : ℝ) ^ (2 / 3 + α)⌋₊ < C.card) :
    (compHitSet G hα0 hα1 C hbig).Nonempty ∧
    (compHitSet G hα0 hα1 C hbig).card ≤ 3 * ⌊(n : ℝ) ^ (2 / 3 + α)⌋₊ * (Nat.log 2 n + 1) ∧
    (∀ v, ((bunch (G.induce (C : Set (Fin n))) (compHitSet G hα0 hα1 C hbig) v).card : ℝ) ≤
      4 * (n : ℝ) ^ (1 / 3 - α)) ∧
    (∀ w, ((cluster (G.induce (C : Set (Fin n))) (compHitSet G hα0 hα1 C hbig) w).card : ℝ) ≤
      4 * (n : ℝ) ^ (1 / 3 - α)) :=
  (compHitSet_exists G hα0 hα1 C hbig).choose_spec

/-- Per-pair dictionary entry helper, factored out so `generalADOMap` rewrites cleanly on
`pairKey u v`. -/
private noncomputable def pairEntry {n : ℕ} (G : SimpleGraph (Fin n)) (α cHat : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 3) (u v : Fin n) : Option (Fin n) := by
  classical
  exact if hr : G.Reachable u v then
    let C := compFinset G u
    if hbig : ⌊(n : ℝ) ^ (2 / 3 + α)⌋₊ < C.card then
      let A := compHitSet G hα0 hα1 C hbig
      let GC := G.induce (C : Set (Fin n))
      let u' : ↥(C : Set (Fin n)) := ⟨u, self_mem_compFinset G u⟩
      let v' : ↥(C : Set (Fin n)) := ⟨v, mem_compFinset_iff.mpr hr⟩
      if v' ∈ A ∨ v' ∈ clusterUnion GC A (bfsPrefix GC (compOrd C) u' (newADOSBig n α cHat)) then
        some ⟨G.dist u v, dist_lt_card hr⟩
      else none
    else some ⟨G.dist u v, dist_lt_card hr⟩
  else none

/-- Per-vertex metadata entry helper (`r = 0`: component rep, `r = 1`: pivot, `r = 2`: distance to
pivot). -/
private noncomputable def metaEntry {n : ℕ} (G : SimpleGraph (Fin n)) (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 3) (v : Fin n) (r : ℕ) : Option (Fin n) := by
  classical
  exact if r = 0 then some (compRep G v)
    else if r = 1 then
      let C := compFinset G v
      if hbig : ⌊(n : ℝ) ^ (2 / 3 + α)⌋₊ < C.card then
        let A := compHitSet G hα0 hα1 C hbig
        let hA := (compHitSet_spec G hα0 hα1 C hbig).1
        some (pivot (G.induce (C : Set (Fin n))) A hA ⟨v, self_mem_compFinset G v⟩).1
      else some v
    else
      let C := compFinset G v
      if hbig : ⌊(n : ℝ) ^ (2 / 3 + α)⌋₊ < C.card then
        let A := compHitSet G hα0 hα1 C hbig
        let hA := (compHitSet_spec G hα0 hα1 C hbig).1
        let pv := pivot (G.induce (C : Set (Fin n))) A hA ⟨v, self_mem_compFinset G v⟩
        some ⟨G.dist v pv.1, dist_lt_card (mem_compFinset_iff.mp pv.2)⟩
      else some ⟨0, Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ v)⟩

/-- Partial key-value table encoded into the single FKS dictionary for `G : SimpleGraph (Fin n)`. -/
private noncomputable def generalADOMap {n : ℕ} (G : SimpleGraph (Fin n)) (α cHat : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 3) : Fin (n * n + 3 * n) → Option (Fin n) :=
  fun k =>
    if hk : k.1 < n * n then
      if hn : 0 < n then
        pairEntry G α cHat hα0 hα1 ⟨k.1 / n, Nat.div_lt_of_lt_mul hk⟩ ⟨k.1 % n, Nat.mod_lt _ hn⟩
      else none
    else
      metaEntry G α hα0 hα1 ⟨(k.1 - n * n) / 3, by omega⟩ ((k.1 - n * n) % 3)

private theorem generalADOMap_pairKey {n : ℕ} (G : SimpleGraph (Fin n)) (α cHat : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 3) (u v : Fin n) :
    generalADOMap G α cHat hα0 hα1 (pairKey u v) = pairEntry G α cHat hα0 hα1 u v := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ u)
  have hlt : (pairKey u v).1 < n * n := pairKey_lt u v
  have hdiv : (pairKey u v).1 / n = u.1 := by
    dsimp only [pairKey]
    rw [mul_comm u.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt v.2, add_zero]
  have hmod : (pairKey u v).1 % n = v.1 := by
    dsimp only [pairKey]
    rw [mul_comm u.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.2]
  have hu_eq : (⟨(pairKey u v).1 / n, Nat.div_lt_of_lt_mul hlt⟩ : Fin n) = u := Fin.ext hdiv
  have hv_eq : (⟨(pairKey u v).1 % n, Nat.mod_lt _ hn⟩ : Fin n) = v := Fin.ext hmod
  unfold generalADOMap
  rw [dite_eq_left hlt, dite_eq_left hn, hu_eq, hv_eq]

private theorem generalADOMap_metaKey {n : ℕ} (G : SimpleGraph (Fin n)) (α cHat : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 3) (v : Fin n) (r : Fin 3) :
    generalADOMap G α cHat hα0 hα1 (metaKey v r) = metaEntry G α hα0 hα1 v r.1 := by
  have hge : ¬ (metaKey v r).1 < n * n := by dsimp only [metaKey]; omega
  have hidx : (metaKey v r).1 - n * n = 3 * v.1 + r.1 := by dsimp only [metaKey]; omega
  have hr_lt := r.2
  have hdiv : ((metaKey v r).1 - n * n) / 3 = v.1 := by rw [hidx]; omega
  have hmod : ((metaKey v r).1 - n * n) % 3 = r.1 := by rw [hidx]; omega
  have hv_eq : (⟨((metaKey v r).1 - n * n) / 3, by omega⟩ : Fin n) = v := Fin.ext hdiv
  unfold generalADOMap
  rw [dite_eq_right hge, hv_eq, hmod]

private theorem card_support_generalADOMap_le {n : ℕ} (G : SimpleGraph (Fin n)) (α cHat : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 3) (hc : 1 ≤ cHat) :
    (Finset.univ.filter fun k => (generalADOMap G α cHat hα0 hα1 k).isSome).card ≤
      adoStoredCap n α cHat := by
  classical
  refine le_min ?_ ?_
  · calc (Finset.univ.filter fun k => (generalADOMap G α cHat hα0 hα1 k).isSome).card
        ≤ (Finset.univ : Finset (Fin (n * n + 3 * n))).card := Finset.card_filter_le _ _
      _ = n * n + 3 * n := Fintype.card_fin _
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    set K := Finset.univ.filter fun k => (generalADOMap G α cHat hα0 hα1 k).isSome
    set Kpair := K.filter fun k => k.1 < n * n
    set Kmeta := K.filter fun k => ¬ k.1 < n * n
    have hK_split : K.card = Kpair.card + Kmeta.card :=
      (Finset.card_filter_add_card_filter_not (s := K) (p := fun k => k.1 < n * n)).symm
    have hKmeta_le : Kmeta.card ≤ 3 * n := by
      have hsub : Kmeta ⊆ (Finset.univ : Finset (Fin n)).biUnion fun v =>
          ({metaKey v 0, metaKey v 1, metaKey v 2} : Finset (Fin (n * n + 3 * n))) := by
        intro k hk
        have hge : ¬ k.1 < n * n := (Finset.mem_filter.mp hk).2
        have hlt := k.2
        let v : Fin n := ⟨(k.1 - n * n) / 3, by omega⟩
        refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, ?_⟩
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
        have hr : (k.1 - n * n) % 3 = 0 ∨ (k.1 - n * n) % 3 = 1 ∨ (k.1 - n * n) % 3 = 2 := by
          omega
        rcases hr with h0 | h1 | h2
        · exact Or.inl (Fin.ext (by dsimp [metaKey, v]; omega))
        · exact Or.inr (Or.inl (Fin.ext (by dsimp [metaKey, v]; omega)))
        · exact Or.inr (Or.inr (Fin.ext (by dsimp [metaKey, v]; omega)))
      calc Kmeta.card
          ≤ ((Finset.univ : Finset (Fin n)).biUnion fun v =>
              ({metaKey v 0, metaKey v 1, metaKey v 2} : Finset _)).card := Finset.card_le_card hsub
        _ ≤ ∑ _v : Fin n, 3 :=
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ => by
              calc ({metaKey v 0, metaKey v 1, metaKey v 2} : Finset _).card
                  ≤ ({metaKey v 1, metaKey v 2} : Finset _).card + 1 := Finset.card_insert_le _ _
                _ ≤ ({metaKey v 2} : Finset _).card + 1 + 1 :=
                    Nat.add_le_add_right (Finset.card_insert_le _ _) 1
                _ = 3 := by simp)
        _ = 3 * n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    let storedFor : Fin n → Finset (Fin n) := fun u =>
      Finset.univ.filter fun v => (pairEntry G α cHat hα0 hα1 u v).isSome
    have hKpair_le : Kpair.card ≤ ∑ u : Fin n, (storedFor u).card := by
      have hsub : Kpair ⊆ (Finset.univ : Finset (Fin n)).biUnion fun u =>
          (storedFor u).image (pairKey u) := by
        intro k hk
        obtain ⟨hkK, hklt⟩ := Finset.mem_filter.mp hk
        have hsome : (generalADOMap G α cHat hα0 hα1 k).isSome := (Finset.mem_filter.mp hkK).2
        let u : Fin n := ⟨k.1 / n, Nat.div_lt_of_lt_mul hklt⟩
        let v : Fin n := ⟨k.1 % n, Nat.mod_lt _ hn⟩
        have hpk : pairKey u v = k := Fin.ext (by
          dsimp only [pairKey, u, v]
          have := Nat.div_add_mod k.1 n
          linarith)
        refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, Finset.mem_image.mpr ⟨v, ?_, hpk⟩⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← generalADOMap_pairKey, hpk]
        exact hsome
      calc Kpair.card
          ≤ ((Finset.univ : Finset (Fin n)).biUnion fun u =>
              (storedFor u).image (pairKey u)).card := Finset.card_le_card hsub
        _ ≤ ∑ u : Fin n, ((storedFor u).image (pairKey u)).card := Finset.card_biUnion_le
        _ ≤ ∑ u : Fin n, (storedFor u).card :=
            Finset.sum_le_sum fun u _ => Finset.card_image_le
    have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlog1 : (1 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos (Nat.log 2 n)
    have hstored_u : ∀ u : Fin n, ((storedFor u).card : ℝ) ≤
        35 * cHat * (n : ℝ) ^ (2 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
      intro u
      set C := compFinset G u
      by_cases hbig : ⌊(n : ℝ) ^ (2 / 3 + α)⌋₊ < C.card
      · set A := compHitSet G hα0 hα1 C hbig
        set GC := G.induce (C : Set (Fin n))
        set sBig := newADOSBig n α cHat
        obtain ⟨_, hAcard, _, hCcard⟩ := compHitSet_spec G hα0 hα1 C hbig
        have hsub : storedFor u ⊆
            A.image Subtype.val ∪
            (clusterUnion GC A (bfsPrefix GC (compOrd C) ⟨u, self_mem_compFinset G u⟩ sBig)).image
              Subtype.val := by
          intro v hv
          have hsome := (Finset.mem_filter.mp hv).2
          unfold pairEntry at hsome
          by_cases hr : G.Reachable u v
          · rw [dite_eq_left hr, dite_eq_left hbig] at hsome
            by_cases hmem : (⟨v, mem_compFinset_iff.mpr hr⟩ : ↥(C : Set (Fin n))) ∈ A ∨
                (⟨v, mem_compFinset_iff.mpr hr⟩ : ↥(C : Set (Fin n))) ∈
                  clusterUnion GC A (bfsPrefix GC (compOrd C) ⟨u, self_mem_compFinset G u⟩ sBig)
            · rcases hmem with hA | hCU
              · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨v, _⟩, hA, rfl⟩)
              · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨v, _⟩, hCU, rfl⟩)
            · rw [ite_eq_right hmem] at hsome; simp at hsome
          · rw [dite_eq_right hr] at hsome; simp at hsome
        have hcard1 : (storedFor u).card ≤ A.card +
            (clusterUnion GC A (bfsPrefix GC (compOrd C) ⟨u, self_mem_compFinset G u⟩ sBig)).card :=
          (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
        have hA_r : (A.card : ℝ) ≤
            3 * (n : ℝ) ^ (2 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
          have hfl : (⌊(n : ℝ) ^ (2 / 3 + α)⌋₊ : ℝ) ≤ (n : ℝ) ^ (2 / 3 + α) :=
            Nat.floor_le (by positivity)
          calc (A.card : ℝ)
              ≤ ((3 * ⌊(n : ℝ) ^ (2 / 3 + α)⌋₊ * (Nat.log 2 n + 1) : ℕ) : ℝ) := by
                exact_mod_cast hAcard
            _ = 3 * (⌊(n : ℝ) ^ (2 / 3 + α)⌋₊ : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
                push_cast; ring
            _ ≤ 3 * (n : ℝ) ^ (2 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by gcongr
        have hN_le : (bfsPrefix GC (compOrd C) ⟨u, self_mem_compFinset G u⟩ sBig).card ≤ sBig := by
          by_cases hle : sBig ≤ Fintype.card ↥(C : Set (Fin n)) - 1
          · rw [card_bfsPrefix hle]
          · rw [bfsPrefix_eq_erase_of_ge (G := GC) (ord := compOrd C)
              (v := ⟨u, self_mem_compFinset G u⟩) (s := sBig) (by omega)]
            have hce : (@Finset.erase _ (compOrd C).toDecidableEq
                (Finset.univ : Finset ↥(C : Set (Fin n))) ⟨u, self_mem_compFinset G u⟩).card =
                (Finset.univ : Finset ↥(C : Set (Fin n))).card - 1 :=
              @Finset.card_erase_of_mem _ _ _ (compOrd C).toDecidableEq (Finset.mem_univ _)
            rw [hce, Finset.card_univ]
            omega
        have hsBig_le : (sBig : ℝ) ≤ 8 * cHat * (n : ℝ) ^ (1 / 3 + 2 * α) := by
          rw [show sBig = ⌊8 * cHat * (n : ℝ) ^ (1 / 3 + 2 * α)⌋₊ from newADOSBig_eq n α cHat]
          exact Nat.floor_le (by positivity)
        have hpow_add : (n : ℝ) ^ (1 / 3 + 2 * α) * (n : ℝ) ^ (1 / 3 - α) =
            (n : ℝ) ^ (2 / 3 + α) := by
          rw [← Real.rpow_add hn_rpos]; ring_nf
        have hCU_r : ((clusterUnion GC A
            (bfsPrefix GC (compOrd C) ⟨u, self_mem_compFinset G u⟩ sBig)).card : ℝ) ≤
            32 * cHat * (n : ℝ) ^ (2 / 3 + α) := by
          have hcu := card_clusterUnion_le GC A
            (bfsPrefix GC (compOrd C) ⟨u, self_mem_compFinset G u⟩ sBig)
          calc ((clusterUnion GC A _).card : ℝ)
              ≤ ((∑ w ∈ bfsPrefix GC (compOrd C) ⟨u, self_mem_compFinset G u⟩ sBig,
                  (cluster GC A w).card : ℕ) : ℝ) := by exact_mod_cast hcu
            _ = ∑ w ∈ bfsPrefix GC (compOrd C) ⟨u, self_mem_compFinset G u⟩ sBig,
                  ((cluster GC A w).card : ℝ) := by push_cast; rfl
            _ ≤ ∑ _w ∈ bfsPrefix GC (compOrd C) ⟨u, self_mem_compFinset G u⟩ sBig,
                  (4 * (n : ℝ) ^ (1 / 3 - α)) := Finset.sum_le_sum fun w _ => hCcard w
            _ = ((bfsPrefix GC (compOrd C) ⟨u, self_mem_compFinset G u⟩ sBig).card : ℝ) *
                  (4 * (n : ℝ) ^ (1 / 3 - α)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (sBig : ℝ) * (4 * (n : ℝ) ^ (1 / 3 - α)) := by gcongr
            _ ≤ (8 * cHat * (n : ℝ) ^ (1 / 3 + 2 * α)) * (4 * (n : ℝ) ^ (1 / 3 - α)) := by gcongr
            _ = 32 * cHat * ((n : ℝ) ^ (1 / 3 + 2 * α) * (n : ℝ) ^ (1 / 3 - α)) := by ring
            _ = 32 * cHat * (n : ℝ) ^ (2 / 3 + α) := by rw [hpow_add]
        have hA_r' : 3 * (n : ℝ) ^ (2 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤
            3 * cHat * (n : ℝ) ^ (2 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
          have h1 : 3 * (n : ℝ) ^ (2 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ) =
              1 * (3 * (n : ℝ) ^ (2 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ)) := by ring
          have h2 : 3 * cHat * (n : ℝ) ^ (2 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ) =
              cHat * (3 * (n : ℝ) ^ (2 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ)) := by ring
          rw [h1, h2]
          exact mul_le_mul_of_nonneg_right hc (by positivity)
        have hCU_r' : 32 * cHat * (n : ℝ) ^ (2 / 3 + α) ≤
            32 * cHat * (n : ℝ) ^ (2 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ) :=
          le_mul_of_one_le_right (by positivity) hlog1
        have hcard1_r : ((storedFor u).card : ℝ) ≤ (A.card : ℝ) +
            ((clusterUnion GC A
              (bfsPrefix GC (compOrd C) ⟨u, self_mem_compFinset G u⟩ sBig)).card : ℝ) := by
          exact_mod_cast hcard1
        linarith
      · push Not at hbig
        have hsub : storedFor u ⊆ C := by
          intro v hv
          have hsome := (Finset.mem_filter.mp hv).2
          unfold pairEntry at hsome
          by_cases hr : G.Reachable u v
          · exact mem_compFinset_iff.mpr hr
          · rw [dite_eq_right hr] at hsome; simp at hsome
        have h1 : ((storedFor u).card : ℝ) ≤ (n : ℝ) ^ (2 / 3 + α) := by
          have hle : (storedFor u).card ≤ ⌊(n : ℝ) ^ (2 / 3 + α)⌋₊ :=
            (Finset.card_le_card hsub).trans hbig
          exact (by exact_mod_cast hle : ((storedFor u).card : ℝ) ≤ _).trans
            (Nat.floor_le (by positivity))
        have h2 : (n : ℝ) ^ (2 / 3 + α) ≤
            35 * cHat * (n : ℝ) ^ (2 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
          have h3 : (1 : ℝ) ≤ 35 * cHat * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by nlinarith
          calc (n : ℝ) ^ (2 / 3 + α) = (n : ℝ) ^ (2 / 3 + α) * 1 := (mul_one _).symm
            _ ≤ (n : ℝ) ^ (2 / 3 + α) * (35 * cHat * ((Nat.log 2 n + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = 35 * cHat * (n : ℝ) ^ (2 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by ring
        exact h1.trans h2
    have hpow_n : (n : ℝ) * (n : ℝ) ^ (2 / 3 + α) = (n : ℝ) ^ (5 / 3 + α) := by
      calc (n : ℝ) * (n : ℝ) ^ (2 / 3 + α)
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (2 / 3 + α) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 + (2 / 3 + α)) := (Real.rpow_add hn_rpos _ _).symm
        _ = (n : ℝ) ^ (5 / 3 + α) := by ring_nf
    have hKpair_r : (Kpair.card : ℝ) ≤
        35 * cHat * (n : ℝ) ^ (5 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
      calc (Kpair.card : ℝ)
          ≤ ((∑ u : Fin n, (storedFor u).card : ℕ) : ℝ) := by exact_mod_cast hKpair_le
        _ = ∑ u : Fin n, ((storedFor u).card : ℝ) := by push_cast; rfl
        _ ≤ ∑ _u : Fin n, (35 * cHat * (n : ℝ) ^ (2 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun u _ => hstored_u u
        _ = (n : ℝ) * (35 * cHat * (n : ℝ) ^ (2 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = 35 * cHat * ((n : ℝ) * (n : ℝ) ^ (2 / 3 + α)) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by ring
        _ = 35 * cHat * (n : ℝ) ^ (5 / 3 + α) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by rw [hpow_n]
    have hKpair_nat : Kpair.card ≤
        Nat.ceil (35 * cHat * (n : ℝ) ^ (5 / 3 + α)) * (Nat.log 2 n + 1) := by
      have hceil : 35 * cHat * (n : ℝ) ^ (5 / 3 + α) ≤
          (Nat.ceil (35 * cHat * (n : ℝ) ^ (5 / 3 + α)) : ℝ) := Nat.le_ceil _
      have hprod : (Kpair.card : ℝ) ≤
          ((Nat.ceil (35 * cHat * (n : ℝ) ^ (5 / 3 + α)) * (Nat.log 2 n + 1) : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        exact hKpair_r.trans (mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg _))
      exact_mod_cast hprod
    omega

/-- Compiled static cell-probe ADO for all `n`-vertex graphs `SimpleGraph (Fin n)`, occupying
`adoSpace n α cHat` cells of `adoWordBits n`-bit words and answering queries in `≤ 90` probes. -/
noncomputable def newADODS (n : ℕ) (α cHat : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1 / 3) (hc : 1 ≤ cHat) :
    StaticCellProbeDS (SimpleGraph (Fin n)) (Fin n × Fin n) (Option ℕ)
      (adoSpace n α cHat) (adoWordBits n) adoQueryTime where
  preprocess G :=
    let hb := adoWordBits_bounds n α cHat
    fksBuild (n * n + 3 * n) n (adoStoredCap n α cHat) (adoWordBits n)
      (generalADOMap G α cHat hα0 hα1)
      (card_support_generalADOMap_le G α cHat hα0 hα1 hc) hb.1 hb.2.1 hb.2.2
  query q := adoQueryTree n (adoStoredCap n α cHat) (adoWordBits n) q
  depth_le q := adoQueryTree_depth_le n (adoStoredCap n α cHat) (adoWordBits n) q

/-- Exact behavioral characterization of `newADODS`. -/
private theorem eval_newADODS {n : ℕ} (G : SimpleGraph (Fin n)) {α cHat : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 3) (hc : 1 ≤ cHat) (u v : Fin n) :
    (¬ G.Reachable u v → (newADODS n α cHat hα0 hα1 hc).eval G (u, v) = none) ∧
    (∀ hr : G.Reachable u v,
      if hbig : ⌊(n : ℝ) ^ (2 / 3 + α)⌋₊ < (compFinset G u).card then
        (newADODS n α cHat hα0 hα1 hc).eval G (u, v) =
          some (newADOQuery (G.induce (compFinset G u : Set (Fin n))) (compOrd (compFinset G u))
            (compHitSet G hα0 hα1 (compFinset G u) hbig)
            (compHitSet_spec G hα0 hα1 (compFinset G u) hbig).1
            (newADOSBig n α cHat) ⟨u, self_mem_compFinset G u⟩ ⟨v, mem_compFinset_iff.mpr hr⟩)
      else
        (newADODS n α cHat hα0 hα1 hc).eval G (u, v) = some (G.dist u v)) := by
  classical
  set M := adoStoredCap n α cHat
  set w := adoWordBits n
  set U := n * n + 3 * n
  let m : Mem (8 * M + 3) w := (newADODS n α cHat hα0 hα1 hc).preprocess G
  have heval_eq : (newADODS n α cHat hα0 hα1 hc).eval G (u, v) =
      (adoQueryTree n M w (u, v)).eval m :=
    StaticCellProbeDS.eval_eq _ _ _
  have hlookup : ∀ k : Fin U,
      (fksLookup U M w k).eval m = (generalADOMap G α cHat hα0 hα1 k).map Fin.val := fun k =>
    fksLookup_eval_fksBuild U n M w (generalADOMap G α cHat hα0 hα1)
      (card_support_generalADOMap_le G α cHat hα0 hα1 hc)
      (adoWordBits_bounds n α cHat).1 (adoWordBits_bounds n α cHat).2.1
      (adoWordBits_bounds n α cHat).2.2 k
  rw [heval_eq]
  constructor
  · intro hunr
    have huv : u ≠ v := fun h => hunr (h ▸ SimpleGraph.Reachable.refl u)
    have hrep : compRep G u ≠ compRep G v := fun h => hunr (compRep_eq_iff_reachable.mp h)
    have hrep_val : (compRep G u).1 ≠ (compRep G v).1 := fun h => hrep (Fin.ext h)
    unfold adoQueryTree
    dsimp only
    rw [ite_eq_right huv, eval_fksLookup_bind, hlookup, generalADOMap_metaKey,
      eval_fksLookup_bind, hlookup, generalADOMap_metaKey]
    simp [metaEntry, hrep_val]
  · intro hr
    by_cases huv : u = v
    · subst huv
      have hev : (adoQueryTree n M w (u, u)).eval m = some 0 := by
        unfold adoQueryTree; simp
      split_ifs with hbig
      · rw [hev, newADOQuery_self]
      · rw [hev, G.dist_self]
    · have hrep_eq : compRep G u = compRep G v := compRep_eq_iff_reachable.mpr hr
      have hC_eq : compFinset G u = compFinset G v := compFinset_eq_of_reachable hr
      have hstart : (adoQueryTree n M w (u, v)).eval m =
          match (pairEntry G α cHat hα0 hα1 u v).map Fin.val with
          | some d => some d
          | none =>
            match (pairEntry G α cHat hα0 hα1 v u).map Fin.val with
            | some d => some d
            | none =>
              match (metaEntry G α hα0 hα1 u 1).map Fin.val,
                    (metaEntry G α hα0 hα1 u 2).map Fin.val,
                    (metaEntry G α hα0 hα1 v 1).map Fin.val,
                    (metaEntry G α hα0 hα1 v 2).map Fin.val with
              | some pu, some du, some pv, some dv =>
                if hpu : pu < n then
                  if hpv : pv < n then
                    match (pairEntry G α cHat hα0 hα1 v ⟨pu, hpu⟩).map Fin.val,
                          (pairEntry G α cHat hα0 hα1 u ⟨pv, hpv⟩).map Fin.val with
                    | some dpuv, some dupv => some (min (du + dpuv) (dv + dupv))
                    | _, _ => none
                  else none
                else none
              | _, _, _, _ => none := by
        unfold adoQueryTree
        dsimp only
        have hm0 : ∀ x, metaEntry G α hα0 hα1 x 0 = some (compRep G x) := fun x => by
          unfold metaEntry; simp
        have h1val : (1 : Fin 3).1 = 1 := rfl
        have h2val : (2 : Fin 3).1 = 2 := rfl
        rw [ite_eq_right huv, eval_fksLookup_bind, hlookup, generalADOMap_metaKey,
          eval_fksLookup_bind, hlookup, generalADOMap_metaKey,
          Fin.val_zero, hm0, hm0]
        simp only [Option.map_some, hrep_eq, ne_eq, not_true_eq_false, ↓reduceIte]
        rw [eval_fksLookup_bind, hlookup, generalADOMap_pairKey]
        cases (pairEntry G α cHat hα0 hα1 u v).map Fin.val with
        | some d => rfl
        | none =>
          dsimp only
          rw [eval_fksLookup_bind, hlookup, generalADOMap_pairKey]
          cases (pairEntry G α cHat hα0 hα1 v u).map Fin.val with
          | some d => rfl
          | none =>
            dsimp only
            rw [eval_fksLookup_bind, hlookup, generalADOMap_metaKey,
              eval_fksLookup_bind, hlookup, generalADOMap_metaKey,
              eval_fksLookup_bind, hlookup, generalADOMap_metaKey,
              eval_fksLookup_bind, hlookup, generalADOMap_metaKey,
              h1val, h2val]
            cases (metaEntry G α hα0 hα1 u 1).map Fin.val <;> try rfl
            cases (metaEntry G α hα0 hα1 u 2).map Fin.val <;> try rfl
            cases (metaEntry G α hα0 hα1 v 1).map Fin.val <;> try rfl
            cases (metaEntry G α hα0 hα1 v 2).map Fin.val <;> try rfl
            dsimp only
            split_ifs
            · rw [eval_fksLookup_bind, hlookup, generalADOMap_pairKey,
                eval_fksLookup_bind, hlookup, generalADOMap_pairKey]
              cases (pairEntry G α cHat hα0 hα1 v _).map Fin.val <;> try rfl
              cases (pairEntry G α cHat hα0 hα1 u _).map Fin.val <;> rfl
            · rfl
            · rfl
      rw [hstart]
      split_ifs with hbig
      · set C := compFinset G u
        set GC := G.induce (C : Set (Fin n))
        set A := compHitSet G hα0 hα1 C hbig
        set hA := (compHitSet_spec G hα0 hα1 C hbig).1
        set sBig := newADOSBig n α cHat
        set u' : ↥(C : Set (Fin n)) := ⟨u, self_mem_compFinset G u⟩
        set v' : ↥(C : Set (Fin n)) := ⟨v, mem_compFinset_iff.mpr hr⟩
        have huv' : u' ≠ v' := fun h => huv (congrArg Subtype.val h)
        -- Transport `pairEntry` and `metaEntry` across equal component Finsets via `subst`.
        have hpair_on : ∀ (x y : Fin n) (hxy : G.Reachable x y)
            (hCx : compFinset G x = C) (hxC : x ∈ C) (hyC : y ∈ C),
            pairEntry G α cHat hα0 hα1 x y =
              if (⟨y, hyC⟩ : ↥(C : Set (Fin n))) ∈ A ∨
                  (⟨y, hyC⟩ : ↥(C : Set (Fin n))) ∈
                    clusterUnion GC A (bfsPrefix GC (compOrd C) ⟨x, hxC⟩ sBig) then
                some ⟨G.dist x y, dist_lt_card hxy⟩
              else none := by
          intro x y hxy hCx hxC hyC
          unfold pairEntry
          rw [dite_eq_left hxy]
          have hgen : ∀ (D : Finset (Fin n)) (hDC : D = C) (hxD : x ∈ D) (hyD : y ∈ D),
              (if hb : ⌊(n : ℝ) ^ (2 / 3 + α)⌋₊ < D.card then
                let AD := compHitSet G hα0 hα1 D hb
                let GD := G.induce (D : Set (Fin n))
                if (⟨y, hyD⟩ : ↥(D : Set (Fin n))) ∈ AD ∨
                    (⟨y, hyD⟩ : ↥(D : Set (Fin n))) ∈
                      clusterUnion GD AD (bfsPrefix GD (compOrd D) ⟨x, hxD⟩ sBig) then
                  some (⟨G.dist x y, dist_lt_card hxy⟩ : Fin n)
                else none
              else some (⟨G.dist x y, dist_lt_card hxy⟩ : Fin n)) =
              if (⟨y, hyC⟩ : ↥(C : Set (Fin n))) ∈ A ∨
                  (⟨y, hyC⟩ : ↥(C : Set (Fin n))) ∈
                    clusterUnion GC A (bfsPrefix GC (compOrd C) ⟨x, hxC⟩ sBig) then
                some (⟨G.dist x y, dist_lt_card hxy⟩ : Fin n)
              else none := by
            intro D hDC hxD hyD
            subst hDC
            rw [dite_eq_left hbig]
          exact hgen (compFinset G x) hCx (self_mem_compFinset G x) (mem_compFinset_iff.mpr hxy)
        have hmeta1_on : ∀ (x : Fin n) (hCx : compFinset G x = C) (hxC : x ∈ C),
            metaEntry G α hα0 hα1 x 1 = some (pivot GC A hA ⟨x, hxC⟩).1 := by
          intro x hCx hxC
          unfold metaEntry
          simp only [Nat.one_ne_zero, ↓reduceIte]
          have hgen : ∀ (D : Finset (Fin n)) (hDC : D = C) (hxD : x ∈ D),
              (if hb : ⌊(n : ℝ) ^ (2 / 3 + α)⌋₊ < D.card then
                let AD := compHitSet G hα0 hα1 D hb
                let hAD := (compHitSet_spec G hα0 hα1 D hb).1
                some (pivot (G.induce (D : Set (Fin n))) AD hAD ⟨x, hxD⟩).1
              else some x) = some (pivot GC A hA ⟨x, hxC⟩).1 := by
            intro D hDC hxD
            subst hDC
            rw [dite_eq_left hbig]
          exact hgen (compFinset G x) hCx (self_mem_compFinset G x)
        have hmeta2_on : ∀ (x : Fin n) (hCx : compFinset G x = C) (hxC : x ∈ C),
            metaEntry G α hα0 hα1 x 2 =
              some ⟨G.dist x (pivot GC A hA ⟨x, hxC⟩).1,
                dist_lt_card (mem_compFinset_iff.mp (hCx.symm ▸ (pivot GC A hA ⟨x, hxC⟩).2))⟩ := by
          intro x hCx hxC
          unfold metaEntry
          simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
          have hgen : ∀ (D : Finset (Fin n)) (hDC : D = C) (hxD : x ∈ D)
              (hreach_p : ∀ y : Fin n, y ∈ D → G.Reachable x y),
              (if hb : ⌊(n : ℝ) ^ (2 / 3 + α)⌋₊ < D.card then
                let AD := compHitSet G hα0 hα1 D hb
                let hAD := (compHitSet_spec G hα0 hα1 D hb).1
                let px := pivot (G.induce (D : Set (Fin n))) AD hAD ⟨x, hxD⟩
                some (⟨G.dist x px.1, dist_lt_card (hreach_p px.1 px.2)⟩ : Fin n)
              else some (⟨0, Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ x)⟩ : Fin n)) =
              some (⟨G.dist x (pivot GC A hA ⟨x, hxC⟩).1,
                dist_lt_card (hreach_p (pivot GC A hA ⟨x, hxC⟩).1
                  (hDC.symm ▸ (pivot GC A hA ⟨x, hxC⟩).2))⟩ : Fin n) := by
            intro D hDC hxD hreach_p
            subst hDC
            rw [dite_eq_left hbig]
          exact hgen (compFinset G x) hCx (self_mem_compFinset G x)
            (fun y hy => mem_compFinset_iff.mp hy)
        have hpair_uv := hpair_on u v hr rfl (self_mem_compFinset G u) (mem_compFinset_iff.mpr hr)
        have hpair_vu := hpair_on v u hr.symm hC_eq.symm
          (mem_compFinset_iff.mpr hr) (self_mem_compFinset G u)
        rw [hpair_uv, hpair_vu]
        by_cases h1 : v' ∈ A ∨ v' ∈ clusterUnion GC A (bfsPrefix GC (compOrd C) u' sBig)
        · rw [ite_eq_left h1]
          dsimp only [Option.map]
          congr 1
          rw [newADOQuery_eq_dist_of_mem _ _ _ _ _ (by tauto), dist_induce_compFinset]
        · rw [ite_eq_right h1]
          dsimp only [Option.map]
          by_cases h2 : u' ∈ A ∨ u' ∈ clusterUnion GC A (bfsPrefix GC (compOrd C) v' sBig)
          · rw [ite_eq_left h2]
            dsimp only [Option.map]
            congr 1
            rw [newADOQuery_eq_dist_of_mem _ _ _ _ _ (by tauto), dist_induce_compFinset,
              G.dist_comm]
          · rw [ite_eq_right h2]
            dsimp only [Option.map]
            set pu := pivot GC A hA u'
            set pv := pivot GC A hA v'
            rw [hmeta1_on u rfl u'.2, hmeta2_on u rfl u'.2,
              hmeta1_on v hC_eq.symm v'.2, hmeta2_on v hC_eq.symm v'.2]
            dsimp only [Option.map]
            rw [dite_eq_left pu.1.2, dite_eq_left pv.1.2]
            have hpu_eta : (⟨pu.1.1, pu.1.2⟩ : Fin n) = pu.1 := rfl
            have hpv_eta : (⟨pv.1.1, pv.1.2⟩ : Fin n) = pv.1 := rfl
            rw [hpu_eta, hpv_eta]
            have hr_vpu : G.Reachable v pu.1 := hr.symm.trans (mem_compFinset_iff.mp pu.2)
            have hr_upv : G.Reachable u pv.1 := mem_compFinset_iff.mp pv.2
            have hpair_vpu : pairEntry G α cHat hα0 hα1 v pu.1 =
                some ⟨G.dist v pu.1, dist_lt_card hr_vpu⟩ := by
              rw [hpair_on v pu.1 hr_vpu hC_eq.symm v'.2 pu.2,
                ite_eq_left (Or.inl (pivot_mem GC A hA u'))]
            have hpair_upv : pairEntry G α cHat hα0 hα1 u pv.1 =
                some ⟨G.dist u pv.1, dist_lt_card hr_upv⟩ := by
              rw [hpair_on u pv.1 hr_upv rfl u'.2 pv.2,
                ite_eq_left (Or.inl (pivot_mem GC A hA v'))]
            rw [hpair_vpu, hpair_upv]
            dsimp only [Option.map]
            congr 1
            rw [newADOQuery_eq_min_of_not_mem _ _ _ _ _ huv' (by tauto)]
            have hd1 : GC.dist u' pu = G.dist u pu.1 := dist_induce_compFinset G u u' pu
            have hd2 : GC.dist pu v' = G.dist v pu.1 := by
              rw [dist_induce_compFinset G u pu v', G.dist_comm]
            have hd3 : GC.dist u' pv = G.dist u pv.1 := dist_induce_compFinset G u u' pv
            have hd4 : GC.dist pv v' = G.dist v pv.1 := by
              rw [dist_induce_compFinset G u pv v', G.dist_comm]
            rw [hd1, hd2, hd3, hd4]
            congr 1
            change G.dist v pv.1 + G.dist u pv.1 = G.dist u pv.1 + G.dist v pv.1
            ring
      · unfold pairEntry
        rw [dite_eq_left hr, dite_eq_right hbig]
        rfl

/-- Space upper bound for `adoSpace n α cHat`: `\tilde{O}(cHat * n^{5/3 + α})`. -/
theorem adoSpace_le {n : ℕ} (hn : 1 ≤ n) {α cHat : ℝ} (hα0 : 0 ≤ α) (hc : 1 ≤ cHat) :
    (adoSpace n α cHat : ℝ) ≤
      320 * cHat * (n : ℝ) ^ (5 / 3 + α) * (Real.logb 2 n + 1) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow_ge_n : (n : ℝ) ≤ (n : ℝ) ^ (5 / 3 + α) := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (5 / 3 + α) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (5 / 3 + α) := hn1.trans hpow_ge_n
  have hlog_le : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
    have h2 : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    rw [Nat.cast_pow, Nat.cast_ofNat] at h2
    have hlog2 : (Nat.log 2 n : ℝ) = Real.logb 2 ((2 : ℝ) ^ Nat.log 2 n) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    rw [hlog2]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) h2
  have hlog_nonneg : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) hn1
  have hcap_le : adoStoredCap n α cHat ≤
      Nat.ceil (35 * cHat * (n : ℝ) ^ (5 / 3 + α)) * (Nat.log 2 n + 1) + 3 * n :=
    Nat.min_le_right _ _
  have hceil_lt : (Nat.ceil (35 * cHat * (n : ℝ) ^ (5 / 3 + α)) : ℝ) <
      35 * cHat * (n : ℝ) ^ (5 / 3 + α) + 1 := Nat.ceil_lt_add_one (by positivity)
  have h1 : (adoSpace n α cHat : ℝ) ≤
      8 * ((Nat.ceil (35 * cHat * (n : ℝ) ^ (5 / 3 + α)) : ℝ) * ((Nat.log 2 n : ℝ) + 1) +
        3 * (n : ℝ)) + 3 := by
    unfold adoSpace
    have : 8 * adoStoredCap n α cHat + 3 ≤
        8 * (Nat.ceil (35 * cHat * (n : ℝ) ^ (5 / 3 + α)) * (Nat.log 2 n + 1) + 3 * n) + 3 := by
      omega
    exact_mod_cast this
  have hcn_ge1 : (1 : ℝ) ≤ cHat * (n : ℝ) ^ (5 / 3 + α) := by nlinarith
  have hcn_ge_n : (n : ℝ) ≤ cHat * (n : ℝ) ^ (5 / 3 + α) := by nlinarith
  have h2 : (Nat.ceil (35 * cHat * (n : ℝ) ^ (5 / 3 + α)) : ℝ) ≤
      36 * cHat * (n : ℝ) ^ (5 / 3 + α) := by linarith
  have h3 : ((Nat.log 2 n : ℝ) + 1) ≤ Real.logb 2 n + 1 := by linarith
  have hprod : (Nat.ceil (35 * cHat * (n : ℝ) ^ (5 / 3 + α)) : ℝ) * ((Nat.log 2 n : ℝ) + 1) ≤
      (36 * cHat * (n : ℝ) ^ (5 / 3 + α)) * (Real.logb 2 n + 1) :=
    mul_le_mul h2 h3 (by positivity) (by positivity)
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 n + 1 := by linarith
  have h3n : 3 * (n : ℝ) ≤ 3 * cHat * (n : ℝ) ^ (5 / 3 + α) * (Real.logb 2 n + 1) := by
    calc 3 * (n : ℝ) ≤ 3 * (cHat * (n : ℝ) ^ (5 / 3 + α)) := by linarith
      _ ≤ 3 * (cHat * (n : ℝ) ^ (5 / 3 + α)) * (Real.logb 2 n + 1) :=
          le_mul_of_one_le_right (by positivity) hlog1
      _ = 3 * cHat * (n : ℝ) ^ (5 / 3 + α) * (Real.logb 2 n + 1) := by ring
  have hconst : (3 : ℝ) ≤ 3 * cHat * (n : ℝ) ^ (5 / 3 + α) * (Real.logb 2 n + 1) := by
    calc (3 : ℝ) ≤ 3 * (cHat * (n : ℝ) ^ (5 / 3 + α)) := by linarith
      _ ≤ 3 * (cHat * (n : ℝ) ^ (5 / 3 + α)) * (Real.logb 2 n + 1) :=
          le_mul_of_one_le_right (by positivity) hlog1
      _ = 3 * cHat * (n : ℝ) ^ (5 / 3 + α) * (Real.logb 2 n + 1) := by ring
  linarith

/-- Inducing on `Finset.univ` preserves `partialRad`. -/
private theorem partialRad_induce_univ {n : ℕ} [Nonempty (Fin n)] {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (s : ℕ)
    [Nonempty ↥((Finset.univ : Finset (Fin n)) : Set (Fin n))] :
    partialRad (G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n)))
      (compOrd (Finset.univ : Finset (Fin n))) s = partialRad G inferInstance s := by
  classical
  let U : Finset (Fin n) := Finset.univ
  have _ : Nonempty ↥(U : Set (Fin n)) := ⟨⟨Classical.arbitrary (Fin n), Finset.mem_univ _⟩⟩
  set Gu := G.induce (U : Set (Fin n))
  have hconn_u : Gu.Connected := by
    refine SimpleGraph.Connected.mk fun a b => ?_
    obtain ⟨p⟩ := hconn a.1 b.1
    exact ⟨p.induce _ fun _ _ => Finset.mem_univ _⟩
  have hedist_eq : ∀ a b : ↥(U : Set (Fin n)), Gu.edist a b = G.edist a.1 b.1 := by
    intro a b
    have h1 : G.edist a.1 b.1 ≤ Gu.edist a b :=
      (SimpleGraph.Embedding.induce (G := G) _).toHom.edist_le a b
    have h2 : Gu.edist a b ≤ G.edist a.1 b.1 := by
      obtain ⟨p, hp⟩ := (hconn a.1 b.1).exists_walk_length_eq_dist
      calc Gu.edist a b
          ≤ ((p.induce _ fun _ _ => Finset.mem_univ _).length : ℕ∞) := SimpleGraph.edist_le _
        _ = (p.length : ℕ∞) := by rw [SimpleGraph.Walk.length_induce]
        _ = (G.dist a.1 b.1 : ℕ∞) := by rw [hp]
        _ = G.edist a.1 b.1 := (hconn a.1 b.1).coe_dist_eq_edist
    exact le_antisymm h2 h1
  have hecc_eq : ∀ a : ↥(U : Set (Fin n)),
      partialEcc Gu (compOrd U) a s = partialEcc G inferInstance a.1 s := by
    intro a
    have hcard_ball : ∀ r : ℕ, (puncturedBall Gu a r).card = (puncturedBall G a.1 r).card := by
      intro r
      have himg : (puncturedBall Gu a r).image Subtype.val = puncturedBall G a.1 r := by
        ext x
        simp only [Finset.mem_image, mem_puncturedBall_iff, hedist_eq]
        constructor
        · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
        · intro hx; exact ⟨⟨x, Finset.mem_univ _⟩, hx, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    have heccent_eq : Gu.eccent a = G.eccent a.1 := by
      refine le_antisymm ?_ ?_
      · exact iSup_le fun b => (hedist_eq a b).le.trans G.edist_le_eccent
      · exact iSup_le fun x => by
          rw [← hedist_eq a ⟨x, Finset.mem_univ _⟩]
          exact Gu.edist_le_eccent
    have hcard_V : Fintype.card ↥(U : Set (Fin n)) = Fintype.card (Fin n) := by
      simp [U]
    refine le_antisymm ?_ ?_
    · by_cases hle : s ≤ Fintype.card (Fin n) - 1
      · refine le_partialEcc_of_connected hconn ?_ ?_
        · rw [← heccent_eq, coe_partialEcc_of_connected hconn_u]
          exact partialEccENat_le_eccent Gu (compOrd U) a s
        · rw [puncturedBall_subset_bfsPrefix_iff hle, ← hcard_ball]
          have hsub := puncturedBall_partialEcc_subset_bfsPrefix hconn_u (compOrd U) a s
          exact (Finset.card_le_card hsub).trans_eq (card_bfsPrefix (by omega))
      · calc partialEcc Gu (compOrd U) a s
            ≤ (Gu.eccent a).toNat := partialEcc_le_eccent_toNat hconn_u (compOrd U) a s
          _ = (G.eccent a.1).toNat := by rw [heccent_eq]
          _ = partialEcc G inferInstance a.1 (Fintype.card (Fin n) - 1) :=
              (partialEcc_card_sub_one hconn inferInstance a.1).symm
          _ ≤ partialEcc G inferInstance a.1 s := partialEcc_mono hconn (by omega)
    · by_cases hle : s ≤ Fintype.card (Fin n) - 1
      · refine le_partialEcc_of_connected hconn_u ?_ ?_
        · rw [heccent_eq, coe_partialEcc_of_connected hconn]
          exact partialEccENat_le_eccent G inferInstance a.1 s
        · rw [puncturedBall_subset_bfsPrefix_iff (by omega), hcard_ball]
          have hsub := puncturedBall_partialEcc_subset_bfsPrefix hconn inferInstance a.1 s
          exact (Finset.card_le_card hsub).trans_eq (card_bfsPrefix hle)
      · calc partialEcc G inferInstance a.1 s
            ≤ (G.eccent a.1).toNat := partialEcc_le_eccent_toNat hconn inferInstance a.1 s
          _ = (Gu.eccent a).toNat := by rw [heccent_eq]
          _ = partialEcc Gu (compOrd U) a (Fintype.card ↥(U : Set (Fin n)) - 1) :=
              (partialEcc_card_sub_one hconn_u (compOrd U) a).symm
          _ ≤ partialEcc Gu (compOrd U) a s := partialEcc_mono hconn_u (by omega)
  refine le_antisymm ?_ ?_
  · refine le_partialRad fun v => ?_
    rw [← hecc_eq ⟨v, Finset.mem_univ _⟩]
    exact partialRad_le_partialEcc _ _ _ _
  · refine le_partialRad fun a => ?_
    rw [hecc_eq a]
    exact partialRad_le_partialEcc _ _ _ _

/-- **Lemma 4.3** (`tho:main_1`, `main.tex:600-602`): for any `0 ≤ α < 1/3` and `cHat ≥ 1`,
`newADODS n α cHat` is a uniform constant-query-time (`≤ 90` probes), `O(log n)`-word-size,
`O(cHat * n^{5/3 + α} * (log₂ n + 1))`-space static cell-probe ADO achieving
`(2, 1 - rad_G(cHat * n^{3α}))`-stretch on every connected `n`-vertex graph `G`. -/
theorem lemma_ado_tradeoff {α cHat : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 3) (hc : 1 ≤ cHat) :
    (∀ n ≥ 1, (adoSpace n α cHat : ℝ) ≤
      320 * cHat * (n : ℝ) ^ (5 / 3 + α) * (Real.logb 2 n + 1)) ∧
    (∀ n, adoWordBits n ≤ 14 * (Nat.log 2 n + 1)) ∧
    (∀ (n : ℕ) [Nonempty (Fin n)] (G : SimpleGraph (Fin n)), G.Connected →
      HasStretch G 2 (1 - (partialRadReal G inferInstance (cHat * (n : ℝ) ^ (3 * α)) : ℝ))
        (fun u v => (newADODS n α cHat hα0 hα1 hc).eval G (u, v))) := by
  refine ⟨fun n hn => adoSpace_le hn hα0 hc, adoWordBits_bound, fun n _ G hconn => ?_⟩
  rw [hasStretch_iff]
  intro u v
  have hreach : G.Reachable u v := hconn u v
  refine ⟨fun hnr => absurd hreach hnr, fun _ => ?_⟩
  have hev := (eval_newADODS G hα0 hα1 hc u v).2 hreach
  have hC_univ : compFinset G u = Finset.univ := by
    ext x; simp [mem_compFinset_iff, hconn u x]
  split_ifs at hev with hbig
  · refine ⟨_, hev, ?_, ?_⟩
    · set GC := G.induce (compFinset G u : Set (Fin n))
      set A := compHitSet G hα0 hα1 (compFinset G u) hbig
      set hA := (compHitSet_spec G hα0 hα1 (compFinset G u) hbig).1
      have hge := newADOQuery_ge_dist (connected_induce_compFinset G u) (compOrd _) hA
        (newADOSBig n α cHat) ⟨u, self_mem_compFinset G u⟩ ⟨v, mem_compFinset_iff.mpr hreach⟩
      rw [dist_induce_compFinset] at hge
      exact_mod_cast hge
    · have hn_pos : 1 ≤ n := Nat.succ_le_of_lt (by simpa using Fintype.card_pos (α := Fin n))
      have _ : Nonempty ↥(compFinset G u : Set (Fin n)) := ⟨⟨u, self_mem_compFinset G u⟩⟩
      have _ : Nonempty ↥((Finset.univ : Finset (Fin n)) : Set (Fin n)) :=
        ⟨⟨u, Finset.mem_univ _⟩⟩
      set GC := G.induce (compFinset G u : Set (Fin n))
      set A := compHitSet G hα0 hα1 (compFinset G u) hbig
      obtain ⟨hA, _, hB, _⟩ := compHitSet_spec G hα0 hα1 (compFinset G u) hbig
      have hrad_eq : partialRadReal GC (compOrd (compFinset G u)) (cHat * (n : ℝ) ^ (3 * α)) =
          partialRadReal G inferInstance (cHat * (n : ℝ) ^ (3 * α)) := by
        rw [partialRadReal_eq, partialRadReal_eq]
        have hEq : ∀ (D : Finset (Fin n)) [Nonempty ↥(D : Set (Fin n))] (hD : D = Finset.univ),
            partialRad (G.induce (D : Set (Fin n))) (compOrd D) ⌊cHat * (n : ℝ) ^ (3 * α)⌋₊ =
            partialRad (G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n)))
              (compOrd (Finset.univ : Finset (Fin n))) ⌊cHat * (n : ℝ) ^ (3 * α)⌋₊ := by
          intro D _ hD; subst hD; rfl
        exact (hEq (compFinset G u) hC_univ).trans (partialRad_induce_univ hconn _)
      have hstretch :
          (newADOQuery GC (compOrd (compFinset G u)) A hA (newADOSBig n α cHat)
            ⟨u, self_mem_compFinset G u⟩ ⟨v, mem_compFinset_iff.mpr hreach⟩ : ℝ) ≤
          max (GC.dist ⟨u, self_mem_compFinset G u⟩ ⟨v, mem_compFinset_iff.mpr hreach⟩ : ℝ)
            (2 * (GC.dist ⟨u, self_mem_compFinset G u⟩ ⟨v, mem_compFinset_iff.mpr hreach⟩ : ℝ) +
              1 - (partialRadReal GC (compOrd (compFinset G u))
                (cHat * (n : ℝ) ^ (3 * α)) : ℝ)) := by
        classical
        set u' : ↥(compFinset G u : Set (Fin n)) := ⟨u, self_mem_compFinset G u⟩
        set v' : ↥(compFinset G u : Set (Fin n)) := ⟨v, mem_compFinset_iff.mpr hreach⟩
        by_cases huv : u' = v'
        · rw [huv, newADOQuery_self]; simp
        · by_cases hEX : u' ∈ A ∨ v' ∈ A ∨
              u' ∈ clusterUnion GC A (bfsPrefix GC (compOrd _) v' (newADOSBig n α cHat)) ∨
              v' ∈ clusterUnion GC A (bfsPrefix GC (compOrd _) u' (newADOSBig n α cHat))
          · rw [newADOQuery_eq_dist_of_mem _ _ _ _ _ hEX]
            exact le_max_left _ _
          · push Not at hEX
            exact (newADOQuery_le_of_not_exact_gen (connected_induce_compFinset G u)
              (compOrd _) hn_pos hα0 hα1 hc hA hB huv hEX.1 hEX.2.1 hEX.2.2.2).1.trans
              (le_max_right _ _)
      rw [dist_induce_compFinset, hrad_eq] at hstretch
      simpa only [sub_eq_add_neg, add_assoc] using hstretch
  · refine ⟨G.dist u v, hev, le_rfl, le_max_left _ _⟩

/-! ### Proof of Theorem 1.4 (`thm:main_degree`) for all (possibly disconnected) graphs -/

/-- A connected finite graph on `≥ 3` vertices has maximum degree at least `2`. -/
private theorem two_le_maxDegree_of_connected_of_three_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (h3 : 3 ≤ Fintype.card V) :
    2 ≤ G.maxDegree := by
  classical
  by_contra hlt
  have hle1 : G.maxDegree ≤ 1 := by omega
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let v₀ : V := Classical.arbitrary V
  have hdeg : ∀ x : V, G.degree x ≤ 1 := fun x => (G.degree_le_maxDegree x).trans hle1
  have hsub : Finset.univ ⊆ insert v₀ (G.neighborFinset v₀) := by
    intro w _
    by_cases hw : w = v₀
    · subst hw; exact Finset.mem_insert_self v₀ _
    · obtain ⟨p, hp⟩ := (hconn v₀ w).exists_walk_length_eq_dist
      have hpos : 0 < p.length := by rw [hp]; exact (hconn v₀ w).pos_dist_of_ne (Ne.symm hw)
      cases p with
      | nil => simp at hpos
      | cons hadj rest =>
        cases rest with
        | nil => exact Finset.mem_insert_of_mem ((G.mem_neighborFinset v₀ w).mpr hadj)
        | cons hadj2 rest2 =>
          rename_i x y
          have hv₀_ne_y : v₀ ≠ y := by
            intro hEq
            subst hEq
            have hle : G.dist v₀ w ≤ rest2.length := SimpleGraph.dist_le rest2
            simp only [SimpleGraph.Walk.length_cons] at hp
            omega
          have hpair : ({v₀, y} : Finset V) ⊆ G.neighborFinset x := by
            intro z hz
            rw [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact (G.mem_neighborFinset x _).mpr hadj.symm
            · exact (G.mem_neighborFinset x _).mpr hadj2
          have hcard2 : 2 ≤ G.degree x := by
            rw [← G.card_neighborFinset_eq_degree]
            calc 2 = ({v₀, y} : Finset V).card := (Finset.card_pair hv₀_ne_y).symm
              _ ≤ (G.neighborFinset x).card := Finset.card_le_card hpair
          have := hdeg x
          omega
  have hcard : Fintype.card V ≤ 2 := by
    calc Fintype.card V = (Finset.univ : Finset V).card := (Finset.card_univ).symm
      _ ≤ (insert v₀ (G.neighborFinset v₀)).card := Finset.card_le_card hsub
      _ ≤ (G.neighborFinset v₀).card + 1 := Finset.card_insert_le _ _
      _ = G.degree v₀ + 1 := by rw [G.card_neighborFinset_eq_degree]
      _ ≤ 2 := by have := hdeg v₀; omega
  omega

/-- Induced subgraphs never increase maximum degree. -/
private theorem maxDegree_induce_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (S : Finset V) [DecidableRel (G.induce (S : Set V)).Adj] :
    (G.induce (S : Set V)).maxDegree ≤ G.maxDegree := by
  classical
  refine (G.induce (S : Set V)).maxDegree_le_of_forall_degree_le G.maxDegree fun v => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : ((G.induce (S : Set V)).neighborFinset v).image Subtype.val ⊆
      G.neighborFinset v.1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [SimpleGraph.mem_neighborFinset] at hy ⊢
    exact hy
  calc ((G.induce (S : Set V)).neighborFinset v).card
      = (((G.induce (S : Set V)).neighborFinset v).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (G.neighborFinset v.1).card := Finset.card_le_card hsub
    _ = G.degree v.1 := G.card_neighborFinset_eq_degree v.1
    _ ≤ G.maxDegree := G.degree_le_maxDegree v.1

/-- **Theorem 1.4 (explicit universal constant form)** (`thm:main_degree`, `main.tex:230-232,
623-625`): for every positive real `c > 0`, positive integer `k ≥ 1`, and real `0 < ε ≤ 1 / k`,
there exists a uniform constant-query-time (`≤ 90` probes), `O(log n)`-word-size
`(2, 1 - k)`-stretch ADO family for all (connected or disconnected) unweighted undirected graphs
with `Δ_G ≤ c * n^{1/k - ε}`, using at most
`320 * max 1 (2 * c^k) * n^{2 - kε/3} * (log₂ n + 1)` cells. -/
theorem thm_main_degree_explicit_const {c : ℝ} (_hc : 0 < c) {k : ℕ} (hk : 1 ≤ k)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / (k : ℝ)) :
    ∃ ado : ApproxDistanceOracleFamily
      (fun n G => by classical exact (G.maxDegree : ℝ) ≤ c * (n : ℝ) ^ ((1 : ℝ) / k - ε))
      (fun _ => 2) (fun _ => 1 - (k : ℝ)),
      ado.queryTime = adoQueryTime ∧
      ∀ n ≥ 1, (ado.space n : ℝ) ≤
        320 * max 1 (2 * c ^ k) * (n : ℝ) ^ (2 - (k : ℝ) * ε / 3) * (Real.logb 2 n + 1) := by
  classical
  set α : ℝ := (1 - (k : ℝ) * ε) / 3
  set cHat : ℝ := max 1 (2 * c ^ k)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hα0 : 0 ≤ α := by
    have hke : (k : ℝ) * ε ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hε1 hk_pos.le
      rwa [mul_one_div_cancel hk_pos.ne'] at this
    dsimp only [α]
    linarith
  have hα1 : α < 1 / 3 := by
    have hke_pos : 0 < (k : ℝ) * ε := mul_pos hk_pos hε0
    dsimp only [α]
    linarith
  have hcHat : 1 ≤ cHat := le_max_left 1 _
  have hexp_space : 5 / 3 + α = 2 - (k : ℝ) * ε / 3 := by dsimp only [α]; ring
  have hexp_rad : 3 * α = 1 - (k : ℝ) * ε := by dsimp only [α]; ring
  let ado : ApproxDistanceOracleFamily
      (fun n G => by classical exact (G.maxDegree : ℝ) ≤ c * (n : ℝ) ^ ((1 : ℝ) / k - ε))
      (fun _ => 2) (fun _ => 1 - (k : ℝ)) :=
    { space := fun n => adoSpace n α cHat
      wordBits := adoWordBits
      queryTime := adoQueryTime
      wordBits_bound := ⟨14, adoWordBits_bound⟩
      ds := fun n => (newADODS n α cHat hα0 hα1 hcHat).reduce Subtype.val id id
      correct := fun n ⟨G, hΔ⟩ => by
        rw [hasStretch_iff]
        intro u v
        simp only [StaticCellProbeDS.eval_reduce, id_eq]
        have hev := eval_newADODS G hα0 hα1 hcHat u v
        refine ⟨hev.1, fun hreach => ?_⟩
        have hev_r := hev.2 hreach
        split_ifs at hev_r with hbig
        · refine ⟨_, hev_r, ?_, ?_⟩
          · set GC := G.induce (compFinset G u : Set (Fin n))
            set A := compHitSet G hα0 hα1 (compFinset G u) hbig
            set hA := (compHitSet_spec G hα0 hα1 (compFinset G u) hbig).1
            have hge := newADOQuery_ge_dist (connected_induce_compFinset G u) (compOrd _) hA
              (newADOSBig n α cHat) ⟨u, self_mem_compFinset G u⟩ ⟨v, mem_compFinset_iff.mpr hreach⟩
            rw [dist_induce_compFinset] at hge
            exact_mod_cast hge
          · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ u)
            set GC := G.induce (compFinset G u : Set (Fin n))
            set A := compHitSet G hα0 hα1 (compFinset G u) hbig
            obtain ⟨hA, _, hB, _⟩ := compHitSet_spec G hα0 hα1 (compFinset G u) hbig
            set u' : ↥(compFinset G u : Set (Fin n)) := ⟨u, self_mem_compFinset G u⟩
            set v' : ↥(compFinset G u : Set (Fin n)) := ⟨v, mem_compFinset_iff.mpr hreach⟩
            by_cases huv : u' = v'
            · rw [huv, newADOQuery_self]; simp
            · by_cases hEX : u' ∈ A ∨ v' ∈ A ∨
                  u' ∈ clusterUnion GC A (bfsPrefix GC (compOrd _) v' (newADOSBig n α cHat)) ∨
                  v' ∈ clusterUnion GC A (bfsPrefix GC (compOrd _) u' (newADOSBig n α cHat))
              · rw [newADOQuery_eq_dist_of_mem _ _ _ _ _ hEX, dist_induce_compFinset]
                exact le_max_left _ _
              · push Not at hEX
                have _ : Nonempty ↥(compFinset G u : Set (Fin n)) := ⟨u'⟩
                obtain ⟨hstr, hsBig_lt⟩ := newADOQuery_le_of_not_exact_gen
                  (connected_induce_compFinset G u) (compOrd _) hn_pos hα0 hα1 hcHat hA hB
                  huv hEX.1 hEX.2.1 hEX.2.2.2
                have hsBig_ge8 : 8 ≤ newADOSBig n α cHat := by
                  rw [newADOSBig_eq]
                  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
                  have hpow : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 + 2 * α) :=
                    Real.one_le_rpow hn1 (by linarith)
                  exact Nat.le_floor (by norm_num; nlinarith)
                have hC_ge3 : 3 ≤ Fintype.card ↥(compFinset G u : Set (Fin n)) := by omega
                have hΔC_ge2 : 2 ≤ GC.maxDegree :=
                  two_le_maxDegree_of_connected_of_three_le_card (connected_induce_compFinset G u)
                    hC_ge3
                have hΔC_le_G : GC.maxDegree ≤ G.maxDegree := maxDegree_induce_le _
                have h2pow_le_r : (2 : ℝ) * (GC.maxDegree : ℝ) ^ k ≤
                    cHat * (n : ℝ) ^ (3 * α) := by
                  have hΔC_r : (GC.maxDegree : ℝ) ≤ c * (n : ℝ) ^ ((1 : ℝ) / k - ε) :=
                    (by exact_mod_cast hΔC_le_G : (GC.maxDegree : ℝ) ≤ (G.maxDegree : ℝ)).trans hΔ
                  have hpow_k : (GC.maxDegree : ℝ) ^ k ≤
                      c ^ k * (n : ℝ) ^ (1 - (k : ℝ) * ε) := by
                    calc (GC.maxDegree : ℝ) ^ k
                        ≤ (c * (n : ℝ) ^ ((1 : ℝ) / k - ε)) ^ k :=
                          pow_le_pow_left₀ (Nat.cast_nonneg _) hΔC_r k
                      _ = c ^ k * ((n : ℝ) ^ ((1 : ℝ) / k - ε)) ^ k := mul_pow _ _ k
                      _ = c ^ k * ((n : ℝ) ^ ((1 : ℝ) / k - ε)) ^ (k : ℝ) := by
                          rw [Real.rpow_natCast]
                      _ = c ^ k * (n : ℝ) ^ (((1 : ℝ) / k - ε) * (k : ℝ)) := by
                          rw [← Real.rpow_mul (Nat.cast_nonneg n)]
                      _ = c ^ k * (n : ℝ) ^ (1 - (k : ℝ) * ε) := by
                          congr 2
                          field_simp [hk_pos.ne']
                  rw [hexp_rad]
                  calc (2 : ℝ) * (GC.maxDegree : ℝ) ^ k
                      ≤ 2 * (c ^ k * (n : ℝ) ^ (1 - (k : ℝ) * ε)) := by linarith
                    _ = (2 * c ^ k) * (n : ℝ) ^ (1 - (k : ℝ) * ε) := by ring
                    _ ≤ cHat * (n : ℝ) ^ (1 - (k : ℝ) * ε) :=
                        mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity)
                have h2pow_le_s2 : 2 * GC.maxDegree ^ k ≤ ⌊cHat * (n : ℝ) ^ (3 * α)⌋₊ := by
                  refine Nat.le_floor ?_
                  push_cast
                  exact h2pow_le_r
                have hs2_lt_C :
                    ⌊cHat * (n : ℝ) ^ (3 * α)⌋₊ < Fintype.card ↥(compFinset G u : Set (Fin n)) := by
                  rw [← newADOS₂_eq]
                  have hs1_ge1 : 1 ≤ newADOS₁ n α := by
                    rw [newADOS₁_eq]
                    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
                    have hpow : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 - α) :=
                      Real.one_le_rpow hn1 (by linarith)
                    exact Nat.le_floor (by norm_num; linarith)
                  have hprod := newADOS₁_mul_succ_le_newADOSBig hn_pos hα0 hcHat
                  have : newADOS₂ n α cHat ≤ newADOS₁ n α * (newADOS₂ n α cHat + 1) := by nlinarith
                  omega
                have hk_le_rad : k ≤ partialRadReal GC (compOrd (compFinset G u))
                    (cHat * (n : ℝ) ^ (3 * α)) := by
                  rw [partialRadReal_eq]
                  exact le_partialRad_of_two_mul_maxDegree_pow_le
                    (connected_induce_compFinset G u) (compOrd _) hΔC_ge2 h2pow_le_s2 hs2_lt_C
                have hk_le_rad_r : (k : ℝ) ≤ (partialRadReal GC (compOrd (compFinset G u))
                    (cHat * (n : ℝ) ^ (3 * α)) : ℝ) := by exact_mod_cast hk_le_rad
                rw [dist_induce_compFinset] at hstr
                exact (hstr.trans (by linarith)).trans (le_max_right _ _)
        · refine ⟨G.dist u v, hev_r, le_rfl, le_max_left _ _⟩ }
  refine ⟨ado, rfl, fun n hn => ?_⟩
  simpa only [ado, hexp_space] using adoSpace_le hn hα0 hcHat

/-- **Theorem 1.4** (`thm:main_degree`, `main.tex:230-232, 623-625`): for every positive real
constant `c > 0`, positive integer `k ≥ 1`, and real `0 < ε ≤ 1 / k`, there exists a constant-query-
time, `O(log n)`-word-size `(2, 1 - k)`-stretch ADO family for all unweighted undirected graphs
with `Δ_G ≤ c * n^{1/k - ε}` using `\tilde{O}(c^k * n^{2 - kε/3})` space. -/
theorem thm_main_degree {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / (k : ℝ)) :
    ∃ ado : ApproxDistanceOracleFamily
      (fun n G => by classical exact (G.maxDegree : ℝ) ≤ c * (n : ℝ) ^ ((1 : ℝ) / k - ε))
      (fun _ => 2) (fun _ => 1 - (k : ℝ)),
      ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 1,
        (ado.space n : ℝ) ≤ C * c ^ k * (n : ℝ) ^ (2 - (k : ℝ) * ε / 3) * (Real.logb 2 n + 1) := by
  obtain ⟨ado, _, hspace⟩ := thm_main_degree_explicit_const hc hk hε0 hε1
  have hck_pos : 0 < c ^ k := pow_pos hc k
  refine ⟨ado, 320 * max 1 (2 * c ^ k) / c ^ k, by positivity, fun n hn => ?_⟩
  have hmul : 320 * max 1 (2 * c ^ k) / c ^ k * c ^ k = 320 * max 1 (2 * c ^ k) :=
    div_mul_cancel₀ _ hck_pos.ne'
  rw [hmul]
  exact hspace n hn

end Papers.arxiv_2310_12239
