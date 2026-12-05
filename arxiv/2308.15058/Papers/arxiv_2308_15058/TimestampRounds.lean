module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aljoscha Meyer, "Better Prefix
   Authentication", arXiv:2308.15058, https://arxiv.org/abs/2308.15058. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2308_15058.LinkingScheme
public import Papers.arxiv_2308_15058.SkipList
public import Papers.arxiv_2308_15058.CertificatePool
public import Papers.arxiv_2308_15058.CertificateSize

import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith

/-!
# Bounded Timestamping Rounds in `SLLS_2`

This module formalizes Section 4.1 (*Timestamping Rounds*, `main.tex:574-599`) of Aljoscha Meyer,
*Better Prefix Authentication* (`arXiv:2308.15058`). For rounds of length `N = 2 ^ T`:

* Each `1 ≤ n ≤ 2 ^ T` receives a bounded-round certificate pool `roundCertPool T n` consisting of
  the shortest path from `(2 ^ T, T)` to `(n, 0)` together with the shortest path from `(n, 0)` to
  the vertebra `(2 ^ (t - 1), t - 1)` stopping just before `(2 ^ (t - 1), t - 1)` (`main.tex:578`).
* For all `1 ≤ a < b ≤ 2 ^ T`, the unique shortest path from `(b, 0)` to `(a, 0)` is contained in
  `roundCertPool T a ∪ roundCertPool T b` (`main.tex:578-592`).
* The intra-round positional certificate size is exactly `T + 1 = ⌈log_2 N⌉ + 1` (`main.tex:596`).
* Adding an edge from each `(n, 0)` to the final vertex of the previous round (`interRoundDigraph`)
  yields exact positional certificate size `T + 2 = ⌈log_2 N⌉ + 2` (`main.tex:598`).

## Main definitions

* `roundCertPoolInternal`, `roundCertPoolFinset`, `roundCertPool`: bounded-round certificate pools
  for `SLLS_2` with round length `N = 2 ^ T`.
* `InterRoundVertex`, `interRoundDigraph`, `interRoundOut`, `interRoundCertPoolFinset`: inter-round
  extension adding an anchor vertex for the previous timestamping round (`main.tex:598`).

## Main results

* `roundCertPool_contains_shortestPath`: validity of bounded-round certificate pools for all
  `1 ≤ a < b ≤ 2 ^ T` (`main.tex:578`).
* `roundPositionalCert_card`: exact intra-round positional certificate size `T + 1`
  (`main.tex:596`).
* `interRoundPositionalCert_card`: exact inter-round positional certificate size `T + 2`
  (`main.tex:598`).
-/

public section

namespace Papers.arxiv_2308_15058

/-! ### Bounded-round certificate pools in `SLLS_2` (`main.tex:576-596`) -/

/-- Internal vertex set of the bounded-round certificate pool of `n` in a round of length
`N = 2 ^ T` (`main.tex:578`): for `n = 1`, the spine `(2 ^ T, T) → (1, 0)`; for `n ≥ 2` of
generation `t = ⌈log_2 n⌉`, the shortest path `(2 ^ T, T) → (n, 0)` union the shortest path
`(n, 0) → (2 ^ (t - 1), t - 1)` with the final vertebra `(2 ^ (t - 1), t - 1)` removed. -/
noncomputable def roundCertPoolInternal (T : ℕ) (n : ℕ+) : Finset (SkipVertex 2) :=
  if n = 1 then
    (sllsShortestPath 2 (by omega)
      (SkipVertex.vertebra 2 (by omega) T) (SkipVertex.base 2 1)).toFinset
  else
    (sllsShortestPath 2 (by omega)
      (SkipVertex.vertebra 2 (by omega) T) (SkipVertex.base 2 n)).toFinset ∪
    ((sllsShortestPath 2 (by omega)
      (SkipVertex.base 2 n) (SkipVertex.vertebra 2 (by omega) (generation 2 n - 1))).toFinset.erase
      (SkipVertex.vertebra 2 (by omega) (generation 2 n - 1)))

/-- Bounded-round certificate pool embedded into `SllsVertex 2`. -/
noncomputable def roundCertPoolFinset (T : ℕ) (n : ℕ+) : Finset (SllsVertex 2) :=
  (roundCertPoolInternal T n).image Sum.inl

/-- Set-valued bounded-round certificate pool for `SLLS_2`. -/
noncomputable def roundCertPool (T : ℕ) (n : ℕ+) : Set (SllsVertex 2) :=
  (roundCertPoolFinset T n : Set (SllsVertex 2))

/-- No sink belongs to `roundCertPoolFinset T n`. -/
theorem inr_not_mem_roundCertPoolFinset (T : ℕ) (n m : ℕ+) :
    Sum.inr m ∉ roundCertPoolFinset T n := by
  simp [roundCertPoolFinset]

/-- Membership of an internal vertex in `roundCertPoolFinset T n`. -/
theorem inl_mem_roundCertPoolFinset_iff (T : ℕ) (n : ℕ+) (v : SkipVertex 2) :
    Sum.inl v ∈ roundCertPoolFinset T n ↔ v ∈ roundCertPoolInternal T n := by
  simp [roundCertPoolFinset]

/-- No `SkipVertex b` has `predTarget` equal to a vertebra `Sum.inl (SkipVertex.vertebra b hb j)`
because `vertebra j` already sits at maximal level `maxpow b (b ^ j) = j`. -/
private theorem predTarget_ne_vertebra {b : ℕ} (hb : 2 ≤ b) (u : SkipVertex b) (j : ℕ) :
    u.predTarget ≠ Sum.inl (SkipVertex.vertebra b hb j) := by
  intro heq
  cases hp : u.predInternal? with
  | none =>
    have h0 := SkipVertex.predInternal?_eq_none_iff.mp hp
    rw [SkipVertex.predTarget_of_level_zero h0] at heq
    exact Sum.inr_ne_inl heq
  | some p =>
    rw [SkipVertex.predTarget_of_predInternal hp] at heq
    have hpeq : p = SkipVertex.vertebra b hb j := Sum.inl.inj heq
    obtain ⟨_, hpos, hlev⟩ := SkipVertex.predInternal?_eq_some_iff.mp hp
    have hupos : u.pos = b ^ j := by rw [← hpos, hpeq, SkipVertex.vertebra_pos]
    have hulev : u.level = j + 1 := by
      have : p.level = j := by rw [hpeq, SkipVertex.vertebra_level]
      omega
    have hle := u.level_le_maxpow hb
    rw [hupos, maxpow_pow hb j] at hle
    omega

/-- Helper: `SkipVertex.base 2 n ≤ SkipVertex.vertebra 2 _ s` whenever `n.val ≤ 2 ^ s`. -/
private theorem base_le_vertebra_of_le {n : ℕ+} {s : ℕ} (h : n.val ≤ 2 ^ s) :
    SkipVertex.base 2 n ≤ SkipVertex.vertebra 2 (by omega) s := by
  rw [SkipVertex.le_iff]
  simp only [SkipVertex.base_pos, SkipVertex.base_level, SkipVertex.vertebra_pos,
    SkipVertex.vertebra_level]
  rcases eq_or_lt_of_le h with heq | hlt
  · exact Or.inr ⟨heq, Nat.zero_le _⟩
  · exact Or.inl hlt

/-- Helper: `SkipVertex.vertebra 2 _ s ≤ SkipVertex.vertebra 2 _ T` whenever `s ≤ T`. -/
private theorem vertebra_le_vertebra_of_le {s T : ℕ} (h : s ≤ T) :
    SkipVertex.vertebra 2 (by omega) s ≤ SkipVertex.vertebra 2 (by omega) T := by
  rw [SkipVertex.le_iff]
  simp only [SkipVertex.vertebra_pos, SkipVertex.vertebra_level]
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact Or.inr ⟨rfl, le_refl _⟩
  · exact Or.inl (Nat.pow_lt_pow_right (by omega) hlt)

/-- For `t ≤ T`, the shortest path from `vertebra T` to `vertebra t` consists of the vertebrae
`j ∈ {t, ..., T}`. -/
theorem mem_vertebra_to_vertebra_iff {t T : ℕ} (htT : t ≤ T) (v : SkipVertex 2) :
    v ∈ sllsShortestPath 2 (by omega)
        (SkipVertex.vertebra 2 (by omega) T) (SkipVertex.vertebra 2 (by omega) t) ↔
      ∃ j, t ≤ j ∧ j ≤ T ∧ v = SkipVertex.vertebra 2 (by omega) j := by
  have hsplit := sllsShortestPath_split_at_vertebra 2 (by omega) t
    (SkipVertex.base_one_le _) (vertebra_le_vertebra_of_le htT)
  have hbase_le : SkipVertex.base 2 1 ≤ SkipVertex.vertebra 2 (by omega) T :=
    SkipVertex.base_one_le _
  have hspT := spinePath_eq_sllsShortestPath 2 (by omega) T
  have hspt := spinePath_eq_sllsShortestPath 2 (by omega) t
  constructor
  · intro hv
    have hv_in_T : v ∈ spinePath 2 (by omega) T := by
      rw [← hspT, hsplit, List.mem_append]
      exact Or.inl hv
    obtain ⟨j, hjT, rfl⟩ := (mem_spinePath_iff 2 (by omega) T _).mp hv_in_T
    have hge : SkipVertex.vertebra 2 (by omega) t ≤ SkipVertex.vertebra 2 (by omega) j := by
      have hp := (sllsShortestPath_isShortestDipath 2 (by omega)
        (vertebra_le_vertebra_of_le htT)).1
      have hpw : (sllsShortestPath 2 (by omega) (SkipVertex.vertebra 2 (by omega) T)
          (SkipVertex.vertebra 2 (by omega) t)).Pairwise
          (fun a c ↦ SkipVertex.rankIso 2 (by omega) c < SkipVertex.rankIso 2 (by omega) a) :=
        (hp.2.2.2.imp (fun _ _ h ↦ sllsInternal_adj_rank_lt (by omega) h)).pairwise
      obtain ⟨pre, suf, hEq⟩ := List.append_of_mem hv
      cases suf with
      | nil =>
        have hlast := hp.2.2.1
        rw [hEq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        rw [hlast]
      | cons z zs =>
        have hlast := hp.2.2.1
        rw [hEq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
        have hmem_last : SkipVertex.vertebra 2 (by omega) t ∈ z :: zs := by
          have : (SkipVertex.vertebra 2 (by omega) j :: z :: zs).getLast? =
              some (SkipVertex.vertebra 2 (by omega) t) := hlast
          have hne : z :: zs ≠ [] := List.cons_ne_nil _ _
          rw [List.getLast?_cons_cons] at this
          exact List.mem_of_getLast? this
        rw [hEq, List.pairwise_append] at hpw
        have hlt := (List.pairwise_cons.mp hpw.2.1).1 _ hmem_last
        exact le_of_lt ((SkipVertex.rankIso 2 (by omega)).lt_iff_lt.mp hlt)
    have htj : t ≤ j := by
      rw [SkipVertex.le_iff] at hge
      simp only [SkipVertex.vertebra_pos, SkipVertex.vertebra_level] at hge
      rcases hge with hlt | ⟨_, hle⟩
      · by_contra hnot
        have : 2 ^ j ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · exact hle
    exact ⟨j, htj, hjT, rfl⟩
  · rintro ⟨j, htj, hjT, rfl⟩
    have hv_in_T : SkipVertex.vertebra 2 (by omega) j ∈
        sllsShortestPath 2 (by omega)
          (SkipVertex.vertebra 2 (by omega) T) (SkipVertex.base 2 1) := by
      rw [hspT]
      exact (mem_spinePath_iff 2 (by omega) T _).mpr ⟨j, hjT, rfl⟩
    rcases mem_sllsShortestPath_split_at_vertebra 2 (by omega) t
        (SkipVertex.base_one_le _) (vertebra_le_vertebra_of_le htT) hv_in_T with h1 | h2
    · exact h1
    · rw [hspt, mem_spinePath_iff] at h2
      rcases h2 with ⟨j', hj't, heq⟩
      have hjj' : j = j' := by simpa using congrArg SkipVertex.level heq
      have hjeqt : j = t := by omega
      subst hjeqt
      exact List.mem_of_getLast?
        (sllsShortestPath_isShortestDipath 2 (by omega) (vertebra_le_vertebra_of_le htT)).1.2.2.1

/-- Decomposition of `roundCertPoolInternal T n` for `1 < n ≤ 2 ^ T` into the upper spine
`{vertebra j | t < j ≤ T}` and the generation-`t` part of `sllsCertPoolInternal 2 _ n` (with
the lower spine `{vertebra j | j < t}` removed). -/
theorem mem_roundCertPoolInternal_iff {T : ℕ} {n : ℕ+} (hn : 1 < n) (hnT : n.val ≤ 2 ^ T)
    (v : SkipVertex 2) :
    v ∈ roundCertPoolInternal T n ↔
      (∃ j, generation 2 n < j ∧ j ≤ T ∧ v = SkipVertex.vertebra 2 (by omega) j) ∨
      (v ∈ sllsCertPoolInternal 2 (by omega) n ∧
        ∀ j < generation 2 n, v ≠ SkipVertex.vertebra 2 (by omega) j) := by
  have hne1 : n ≠ 1 := ne_of_gt hn
  have ht_pos : 0 < generation 2 n := Nat.clog_pos (by omega) hn
  have htT : generation 2 n ≤ T := Nat.clog_le_of_le_pow hnT
  obtain ⟨hlo, hhi⟩ := generation_bounds (by omega : 2 ≤ 2) hn
  have hbase_le_vt : SkipVertex.base 2 n ≤ SkipVertex.vertebra 2 (by omega) (generation 2 n) :=
    base_le_vertebra_of_le hhi
  have hvt_le_vT : SkipVertex.vertebra 2 (by omega) (generation 2 n) ≤
      SkipVertex.vertebra 2 (by omega) T := vertebra_le_vertebra_of_le htT
  unfold roundCertPoolInternal
  simp only [hne1, ↓reduceIte, Finset.mem_union, List.mem_toFinset, Finset.mem_erase]
  rw [mem_sllsCertPoolInternal_iff (by omega) hn]
  constructor
  · rintro (hupper | ⟨hne_vtm1, hasc⟩)
    · rcases mem_sllsShortestPath_split_at_vertebra 2 (by omega) (generation 2 n)
          hbase_le_vt hvt_le_vT hupper with hsp | hdesc
      · rw [mem_vertebra_to_vertebra_iff htT] at hsp
        rcases hsp with ⟨j, htj, hjT, rfl⟩
        rcases eq_or_lt_of_le htj with rfl | hlt
        · right
          refine ⟨Or.inl ⟨generation 2 n, le_refl _, rfl⟩, fun j hj heq ↦ ?_⟩
          have : generation 2 n = j := by simpa using congrArg SkipVertex.level heq
          omega
        · exact Or.inl ⟨j, hlt, hjT, rfl⟩
      · right
        have hmem_slls : v ∈ sllsCertPoolInternal 2 (by omega) n := by
          rw [mem_sllsCertPoolInternal_of_one_lt 2 (by omega) hn]
          exact Or.inl hdesc
        rw [mem_sllsCertPoolInternal_iff (by omega) hn] at hmem_slls
        refine ⟨hmem_slls, fun j hj heq ↦ ?_⟩
        subst heq
        rw [mem_descPath_iff (by omega) hn] at hdesc
        rcases hdesc with heq | ⟨_, hge, _⟩
        · have : j = generation 2 n := by simpa using congrArg SkipVertex.level heq
          omega
        · simp only [SkipVertex.vertebra_pos, SkipVertex.vertebra_level] at hge
          have h1 := (lowerBound_lt_and_le_upperBound (b := 2) (by omega) n j).2.1
          have h2 : 2 ^ j ≤ 2 ^ (generation 2 n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
    · right
      have hmem_slls : v ∈ sllsCertPoolInternal 2 (by omega) n := by
        rw [mem_sllsCertPoolInternal_of_one_lt 2 (by omega) hn]
        exact Or.inr (Or.inl hasc)
      rw [mem_sllsCertPoolInternal_iff (by omega) hn] at hmem_slls
      refine ⟨hmem_slls, fun j hj heq ↦ ?_⟩
      subst heq
      rw [mem_ascPath_iff (by omega) hn] at hasc
      rcases hasc with hbase | hvt | ⟨_, hlo_b, _, htop⟩
      · have hpos : 2 ^ j = n.val := by simpa using congrArg SkipVertex.pos hbase
        have hpow_le : 2 ^ j ≤ 2 ^ (generation 2 n - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · exact hne_vtm1 hvt
      · simp only [SkipVertex.vertebra_pos, SkipVertex.vertebra_level] at hlo_b htop
        by_cases hjeq : j = generation 2 n - 1
        · have := htop hjeq; subst hjeq; omega
        · have hnest := (bounds_nest (b := 2) (by omega) n
            (show j + 1 ≤ generation 2 n - 1 by omega)).1
          have hpred := pow_pred_le_lowerBound_pred (b := 2) (by omega) hn
          have hpow_le : 2 ^ j ≤ 2 ^ (generation 2 n - 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          omega
  · rintro (⟨j, htj, hjT, rfl⟩ | ⟨hslls, hnot_low⟩)
    · left
      have hsplit := sllsShortestPath_split_at_vertebra 2 (by omega) (generation 2 n)
        hbase_le_vt hvt_le_vT
      rw [hsplit, List.mem_append]
      left
      exact (mem_vertebra_to_vertebra_iff htT _).mpr ⟨j, le_of_lt htj, hjT, rfl⟩
    · have hslls' : v ∈ sllsCertPoolInternal 2 (by omega) n :=
        (mem_sllsCertPoolInternal_iff (by omega) hn v).mpr hslls
      rw [mem_sllsCertPoolInternal_of_one_lt 2 (by omega) hn] at hslls'
      rcases hslls' with hdesc | hasc | hsp
      · left
        have hsplit := sllsShortestPath_split_at_vertebra 2 (by omega) (generation 2 n)
          hbase_le_vt hvt_le_vT
        rw [hsplit, List.mem_append]
        have hne_nil :=
          isDipath_ne_nil (sllsShortestPath_isShortestDipath 2 (by omega) hbase_le_vt).1
        cases hd : sllsShortestPath 2 (by omega)
            (SkipVertex.vertebra 2 (by omega) (generation 2 n)) (SkipVertex.base 2 n) with
        | nil => exact absurd hd hne_nil
        | cons a as =>
          rw [hd, List.mem_cons] at hdesc
          rcases hdesc with rfl | htail
          · have hv_eq : v = SkipVertex.vertebra 2 (by omega) (generation 2 n) := by
              have h1 := (sllsShortestPath_isShortestDipath 2 (by omega) hbase_le_vt).1.2.1
              rw [hd] at h1; exact Option.some.inj h1
            left
            rw [hv_eq]
            exact List.mem_of_getLast?
              (sllsShortestPath_isShortestDipath 2 (by omega) hvt_le_vT).1.2.2.1
          · exact Or.inr htail
      · right
        exact ⟨hnot_low (generation 2 n - 1) (by omega), hasc⟩
      · rw [spinePath_eq_sllsShortestPath, mem_spinePath_iff] at hsp
        rcases hsp with ⟨j, hj, rfl⟩
        exact absurd rfl (hnot_low j (by omega))

/-- Validity of bounded-round certificate pools (`main.tex:578-592`): for all `1 ≤ a < b ≤ 2 ^ T`,
every vertex on the unique shortest path from `(b, 0)` to `(a, 0)` in `SLLS_2` lies in
`roundCertPool T a ∪ roundCertPool T b`. -/
theorem roundCertPool_contains_shortestPath (T : ℕ) {a b : ℕ+}
    (hab : a < b) (hbT : b.val ≤ 2 ^ T) :
    ∀ v ∈ (sllsShortestPath 2 (by omega) (SkipVertex.base 2 b)
        (SkipVertex.base 2 a)).map Sum.inl,
      v ∈ roundCertPool T a ∪ roundCertPool T b := by
  intro x hx
  rw [List.mem_map] at hx
  rcases hx with ⟨v, hv, rfl⟩
  change Sum.inl v ∈ roundCertPoolFinset T a ∨ Sum.inl v ∈ roundCertPoolFinset T b
  rw [inl_mem_roundCertPoolFinset_iff, inl_mem_roundCertPoolFinset_iff]
  have hb1 : 1 < b := lt_of_le_of_lt one_le hab
  have haT : a.val ≤ 2 ^ T := le_trans (le_of_lt hab) hbT
  have htb_pos : 0 < generation 2 b := Nat.clog_pos (by omega) hb1
  have htb_le_T : generation 2 b ≤ T := Nat.clog_le_of_le_pow hbT
  have hta_le_tb : generation 2 a ≤ generation 2 b := Nat.clog_mono_right 2 (le_of_lt hab)
  have hba_le : SkipVertex.base 2 a ≤ SkipVertex.base 2 b :=
    SkipVertex.le_iff.mpr (Or.inl (by simpa using hab))
  rcases eq_or_lt_of_le hta_le_tb with heq | hlt
  · have ha1 : 1 < a := by
      by_contra hnot
      have ha_eq1 : a = 1 := le_antisymm (not_lt.mp hnot) one_le
      have : generation 2 a = 0 := (generation_eq_zero_iff (by omega) a).mpr ha_eq1
      omega
    obtain ⟨hlo_a, hhi_a⟩ := generation_bounds (by omega : 2 ≤ 2) ha1
    obtain ⟨_, hhi_b⟩ := generation_bounds (by omega : 2 ≤ 2) hb1
    have hvt_a : SkipVertex.vertebra 2 (by omega) (generation 2 b - 1) < SkipVertex.base 2 a :=
      SkipVertex.lt_iff.mpr (Or.inl (by simp [← heq, hlo_a]))
    have hvb_le_vt : SkipVertex.base 2 b ≤ SkipVertex.vertebra 2 (by omega) (generation 2 b) :=
      base_le_vertebra_of_le hhi_b
    have hmem_g := (mem_sllsShortestPath_iff_mem_greedyPath 2 (by omega)).mp hv
    have hpool := (sllsAntimonotoneGraph 2 (by omega)).greedyPath_subset_pool_union
      ((SkipVertex.rankIso 2 (by omega)).monotone (le_of_lt hvt_a))
      ((SkipVertex.rankIso 2 (by omega)).monotone hba_le)
      ((SkipVertex.rankIso 2 (by omega)).monotone hvb_le_vt) _ hmem_g
    rcases hpool with hasc | hdesc
    · right
      have hasc' := (mem_sllsShortestPath_iff_mem_greedyPath 2 (by omega)).mpr hasc
      have hv_ge_a : SkipVertex.base 2 a ≤ v := by
        have hp := (sllsShortestPath_isShortestDipath 2 (by omega) hba_le).1
        have hpw : (sllsShortestPath 2 (by omega) (SkipVertex.base 2 b)
            (SkipVertex.base 2 a)).Pairwise
            (fun u w ↦ SkipVertex.rankIso 2 (by omega) w < SkipVertex.rankIso 2 (by omega) u) :=
          (hp.2.2.2.imp (fun _ _ h ↦ sllsInternal_adj_rank_lt (by omega) h)).pairwise
        obtain ⟨pre, suf, hEq⟩ := List.append_of_mem hv
        cases suf with
        | nil =>
          have hlast := hp.2.2.1
          rw [hEq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          rw [hlast]
        | cons z zs =>
          have hlast := hp.2.2.1
          rw [hEq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
          rw [List.getLast?_cons_cons] at hlast
          have hmem_last : SkipVertex.base 2 a ∈ z :: zs := List.mem_of_getLast? hlast
          rw [hEq, List.pairwise_append] at hpw
          have hlt' := (List.pairwise_cons.mp hpw.2.1).1 _ hmem_last
          exact le_of_lt ((SkipVertex.rankIso 2 (by omega)).lt_iff_lt.mp hlt')
      have hv_ne : v ≠ SkipVertex.vertebra 2 (by omega) (generation 2 b - 1) :=
        ne_of_gt (lt_of_lt_of_le hvt_a hv_ge_a)
      have hne1 : b ≠ 1 := ne_of_gt hb1
      unfold roundCertPoolInternal
      simp only [hne1, ↓reduceIte, Finset.mem_union, List.mem_toFinset, Finset.mem_erase]
      exact Or.inr ⟨hv_ne, hasc'⟩
    · left
      have hdesc' := (mem_sllsShortestPath_iff_mem_greedyPath 2 (by omega)).mpr hdesc
      rw [← heq] at hdesc'
      have hne1 : a ≠ 1 := ne_of_gt ha1
      unfold roundCertPoolInternal
      simp only [hne1, ↓reduceIte, Finset.mem_union, List.mem_toFinset]
      left
      have hsplit := sllsShortestPath_split_at_vertebra 2 (by omega) (generation 2 a)
        (base_le_vertebra_of_le hhi_a) (vertebra_le_vertebra_of_le (heq ▸ htb_le_T))
      rw [hsplit, List.mem_append]
      have hne_nil := isDipath_ne_nil
        (sllsShortestPath_isShortestDipath 2 (by omega) (base_le_vertebra_of_le hhi_a)).1
      cases hd : sllsShortestPath 2 (by omega)
          (SkipVertex.vertebra 2 (by omega) (generation 2 a)) (SkipVertex.base 2 a) with
      | nil => exact absurd hd hne_nil
      | cons c cs =>
        rw [hd, List.mem_cons] at hdesc'
        rcases hdesc' with rfl | htail
        · have hv_eq : v = SkipVertex.vertebra 2 (by omega) (generation 2 a) := by
            have h1 := (sllsShortestPath_isShortestDipath 2 (by omega)
              (base_le_vertebra_of_le hhi_a)).1.2.1
            rw [hd] at h1; exact Option.some.inj h1
          left
          rw [hv_eq]
          exact List.mem_of_getLast?
            (sllsShortestPath_isShortestDipath 2 (by omega)
              (vertebra_le_vertebra_of_le (heq ▸ htb_le_T))).1.2.2.1
        · exact Or.inr htail
  · obtain ⟨hlo_b, _⟩ := generation_bounds (by omega : 2 ≤ 2) hb1
    have hclog_a : Nat.clog 2 a.val = generation 2 a := rfl
    have hba_le_vtm1 :
        SkipVertex.base 2 a ≤ SkipVertex.vertebra 2 (by omega) (generation 2 b - 1) :=
      base_le_vertebra_of_le (le_trans (Nat.le_pow_clog (by omega : 1 < 2) a.val)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    have hvtm1_le_vT : SkipVertex.vertebra 2 (by omega) (generation 2 b - 1) ≤
        SkipVertex.vertebra 2 (by omega) T := vertebra_le_vertebra_of_le (by omega)
    have hvtm1_le_bb :
        SkipVertex.vertebra 2 (by omega) (generation 2 b - 1) ≤ SkipVertex.base 2 b :=
      SkipVertex.le_iff.mpr (Or.inl (by simpa using hlo_b))
    rcases mem_sllsShortestPath_split_at_vertebra 2 (by omega) (generation 2 b - 1)
        hba_le_vtm1 hvtm1_le_bb hv with h1 | h2
    · by_cases hveq : v = SkipVertex.vertebra 2 (by omega) (generation 2 b - 1)
      · left
        subst hveq
        have hvtm1_in : SkipVertex.vertebra 2 (by omega) (generation 2 b - 1) ∈
            sllsShortestPath 2 (by omega)
              (SkipVertex.vertebra 2 (by omega) T) (SkipVertex.base 2 a) := by
          have hsplit := sllsShortestPath_split_at_vertebra 2 (by omega) (generation 2 b - 1)
            hba_le_vtm1 hvtm1_le_vT
          rw [hsplit, List.mem_append]
          left
          exact List.mem_of_getLast?
            (sllsShortestPath_isShortestDipath 2 (by omega) hvtm1_le_vT).1.2.2.1
        unfold roundCertPoolInternal
        split_ifs with ha1
        · subst ha1; exact List.mem_toFinset.mpr hvtm1_in
        · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hvtm1_in)
      · right
        have hne1 : b ≠ 1 := ne_of_gt hb1
        unfold roundCertPoolInternal
        simp only [hne1, ↓reduceIte, Finset.mem_union, List.mem_toFinset, Finset.mem_erase]
        exact Or.inr ⟨hveq, h1⟩
    · left
      have hv_in : v ∈ sllsShortestPath 2 (by omega)
          (SkipVertex.vertebra 2 (by omega) T) (SkipVertex.base 2 a) := by
        have hsplit := sllsShortestPath_split_at_vertebra 2 (by omega) (generation 2 b - 1)
          hba_le_vtm1 hvtm1_le_vT
        rw [hsplit, List.mem_append]
        have hne_nil := isDipath_ne_nil
          (sllsShortestPath_isShortestDipath 2 (by omega) hba_le_vtm1).1
        cases hd : sllsShortestPath 2 (by omega)
            (SkipVertex.vertebra 2 (by omega) (generation 2 b - 1)) (SkipVertex.base 2 a) with
        | nil => exact absurd hd hne_nil
        | cons c cs =>
          rw [hd, List.mem_cons] at h2
          rcases h2 with rfl | htail
          · have hv_eq : v = SkipVertex.vertebra 2 (by omega) (generation 2 b - 1) := by
              have h1 := (sllsShortestPath_isShortestDipath 2 (by omega) hba_le_vtm1).1.2.1
              rw [hd] at h1; exact Option.some.inj h1
            left
            rw [hv_eq]
            exact List.mem_of_getLast?
              (sllsShortestPath_isShortestDipath 2 (by omega) hvtm1_le_vT).1.2.2.1
          · exact Or.inr htail
      unfold roundCertPoolInternal
      split_ifs with ha1
      · subst ha1; exact List.mem_toFinset.mpr hv_in
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hv_in)

/-- Exact intra-round positional certificate size in `SLLS_2` (`main.tex:596`): for every
`T : ℕ` and every `n : ℕ+` with `n ≤ 2 ^ T`, the positional certificate of `n` has exact
cardinality `T + 1 = Nat.clog 2 (2 ^ T) + 1`. -/
theorem roundPositionalCert_card (T : ℕ) {n : ℕ+} (hnT : n.val ≤ 2 ^ T) :
    (outNeighborhoodFinset (sllsOut 2 (by omega)) (roundCertPoolFinset T n)).card = T + 1 := by
  by_cases hn1 : n = 1
  · subst hn1
    have hpool : roundCertPoolInternal T 1 =
        (Finset.range (T + 1)).image (SkipVertex.vertebra 2 (by omega)) := by
      unfold roundCertPoolInternal
      simp only [↓reduceIte]
      ext v
      rw [List.mem_toFinset, spinePath_eq_sllsShortestPath 2 (by omega) T,
        mem_spinePath_iff, Finset.mem_image]
      simp only [Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
    have hout_eq : outNeighborhoodFinset (sllsOut 2 (by omega)) (roundCertPoolFinset T 1) =
        (roundCertPoolInternal T 1).image SkipVertex.predTarget := by
      ext w
      rw [mem_outNeighborhoodFinset, Finset.mem_image]
      simp only [roundCertPoolFinset, Finset.mem_image]
      constructor
      · rintro ⟨hnot, x, ⟨u, hu, rfl⟩, hw⟩
        rw [← sllsDigraph_adj_iff_mem_out, sllsDigraph_adj_inl_iff] at hw
        rcases hw with rfl | ⟨u', hj, rfl⟩
        · exact ⟨u, hu, rfl⟩
        · rw [hpool, Finset.mem_image] at hu
          rcases hu with ⟨j, hjr, rfl⟩
          rw [Finset.mem_range] at hjr
          cases j with
          | zero =>
            have hv0 : SkipVertex.vertebra 2 (by omega) 0 = SkipVertex.base 2 1 :=
              SkipVertex.ext (by simp) (by simp)
            rw [hv0, (SkipVertex.jumpTarget?_eq_none_iff (by omega) _).mpr rfl] at hj
            simp at hj
          | succ j =>
            rw [SkipVertex.jumpTarget?_vertebra (by omega) j] at hj
            simp only [Option.some.injEq] at hj
            subst hj
            exact absurd ⟨SkipVertex.vertebra 2 (by omega) j,
              by rw [hpool]; exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩,
              rfl⟩ hnot
      · rintro ⟨u, hu, rfl⟩
        refine ⟨?_, Sum.inl u, ⟨u, hu, rfl⟩, ?_⟩
        · rintro ⟨y, hy, heq⟩
          rw [hpool, Finset.mem_image] at hy
          rcases hy with ⟨j, _, rfl⟩
          exact predTarget_ne_vertebra (by omega) u j heq.symm
        · rw [← sllsDigraph_adj_iff_mem_out, sllsDigraph_adj_inl_iff]
          exact Or.inl rfl
    rw [hout_eq, Finset.card_image_of_injective _ (SkipVertex.predTarget_injective 2), hpool,
      Finset.card_image_of_injective]
    · exact Finset.card_range (T + 1)
    · intro i j hij; simpa using congrArg SkipVertex.level hij
  · have hn : 1 < n := lt_of_le_of_ne one_le (Ne.symm hn1)
    let t := generation 2 n
    have ht_pos : 0 < t := Nat.clog_pos (by omega) hn
    have htT : t ≤ T := Nat.clog_le_of_le_pow hnT
    obtain ⟨hlo, hhi⟩ := generation_bounds (by omega : 2 ≤ 2) hn
    have hpred_t : 2 ^ (t - 1) ≤ lowerBound 2 n (t - 1) :=
      pow_pred_le_lowerBound_pred (b := 2) (by omega) hn
    let vtm1 : SkipVertex 2 := SkipVertex.vertebra 2 (by omega) (t - 1)
    let G_n : Finset (SkipVertex 2) :=
      (sllsCertPoolInternal 2 (by omega) n).filter
        (fun v ↦ ∀ j < t, v ≠ SkipVertex.vertebra 2 (by omega) j)
    let S_low : Finset (SkipVertex 2) := (Finset.range t).image (SkipVertex.vertebra 2 (by omega))
    let S_up : Finset (SkipVertex 2) :=
      (Finset.range (T - t)).image (fun i ↦ SkipVertex.vertebra 2 (by omega) (t + 1 + i))
    have hslls_eq : sllsCertPoolInternal 2 (by omega) n = G_n ∪ S_low := by
      ext v
      simp only [G_n, S_low, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
        Finset.mem_range]
      constructor
      · intro hv
        by_cases hlow : ∃ j < t, v = SkipVertex.vertebra 2 (by omega) j
        · rcases hlow with ⟨j, hj, rfl⟩
          exact Or.inr ⟨j, hj, rfl⟩
        · push Not at hlow
          exact Or.inl ⟨hv, hlow⟩
      · rintro (⟨hv, _⟩ | ⟨j, hj, rfl⟩)
        · exact hv
        · rw [mem_sllsCertPoolInternal_iff (by omega) hn]
          exact Or.inl ⟨j, le_of_lt hj, rfl⟩
    have hround_eq : roundCertPoolInternal T n = G_n ∪ S_up := by
      ext v
      rw [mem_roundCertPoolInternal_iff hn hnT]
      simp only [G_n, S_up, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro (⟨j, htj, hjT, rfl⟩ | ⟨hv, hnot⟩)
        · exact Or.inr ⟨j - (t + 1), by omega, by congr 1; omega⟩
        · exact Or.inl ⟨hv, hnot⟩
      · rintro (⟨hv, hnot⟩ | ⟨i, hi, rfl⟩)
        · exact Or.inr ⟨hv, hnot⟩
        · exact Or.inl ⟨t + 1 + i, by omega, by omega, rfl⟩
    have hnot_vtm1 : vtm1 ∉ roundCertPoolInternal T n := by
      rw [mem_roundCertPoolInternal_iff hn hnT]
      rintro (⟨j, htj, _, heq⟩ | ⟨_, hnot⟩)
      · have : t - 1 = j := by simpa [vtm1] using congrArg SkipVertex.level heq
        omega
      · exact hnot (t - 1) (by omega) rfl
    have hvt_mem_G : SkipVertex.vertebra 2 (by omega) t ∈ G_n := by
      rw [Finset.mem_filter]
      refine ⟨(mem_sllsCertPoolInternal_iff (by omega) hn _).mpr (Or.inl ⟨t, le_refl _, rfl⟩), ?_⟩
      intro j hj heq
      have : t = j := by simpa using congrArg SkipVertex.level heq
      omega
    have hvt_mem : SkipVertex.vertebra 2 (by omega) t ∈ roundCertPoolInternal T n := by
      rw [hround_eq, Finset.mem_union]
      exact Or.inl hvt_mem_G
    have hjump_out : ∀ u ∈ roundCertPoolInternal T n, ∀ w,
        u.jumpTarget? (by omega) = some w →
        w ∉ roundCertPoolInternal T n → w = vtm1 := by
      intro u hu w hj hw_not
      rw [hround_eq, Finset.mem_union] at hu
      rcases hu with huG | huUp
      · rw [Finset.mem_filter] at huG
        have hw_slls := sllsCertPool_jump_closed 2 (by omega) n huG.1 hj
        by_contra hne
        apply hw_not
        rw [hround_eq, Finset.mem_union]
        left
        rw [Finset.mem_filter]
        refine ⟨hw_slls, fun j hjlt hweq ↦ ?_⟩
        subst hweq
        have hvtm1_lt_u : vtm1 < u := by
          have hu_iff := (mem_sllsCertPoolInternal_iff (by omega) hn u).mp huG.1
          rcases hu_iff with ⟨k, hk, rfl⟩ | ⟨_, hgt, _⟩ | ⟨hlev, hgt, _⟩
          · have hkeq : k = t := by
              rcases eq_or_lt_of_le hk with rfl | hlt
              · rfl
              · exact absurd rfl (huG.2 k hlt)
            subst hkeq
            exact SkipVertex.lt_iff.mpr (Or.inl (by
              simp only [vtm1, SkipVertex.vertebra_pos]
              exact Nat.pow_lt_pow_right (by omega) (by omega)))
          · exact SkipVertex.lt_iff.mpr (Or.inl (by simpa [vtm1] using hgt))
          · have hnest := (bounds_nest (b := 2) (by omega) n
              (show u.level + 1 ≤ t - 1 by omega)).1
            exact SkipVertex.lt_iff.mpr (Or.inl (by
              simp only [vtm1, SkipVertex.vertebra_pos]; omega))
        have hbar := vertebra_barrier (by omega) (t - 1)
          ((sllsInternalDigraph_adj_iff 2 (by omega)).mpr (Or.inr hj)) hvtm1_lt_u
        have hlt_j : j < t - 1 := by
          rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hjlt) with rfl | hlt
          · exact absurd rfl hne
          · exact hlt
        have hlt_v : SkipVertex.vertebra 2 (by omega) j < vtm1 :=
          SkipVertex.lt_iff.mpr (Or.inl (by
            simp only [vtm1, SkipVertex.vertebra_pos]
            exact Nat.pow_lt_pow_right (by omega) hlt_j))
        exact not_lt_of_ge hbar hlt_v
      · simp only [S_up, Finset.mem_image, Finset.mem_range] at huUp
        rcases huUp with ⟨i, hi, rfl⟩
        have hjv : (SkipVertex.vertebra 2 (by omega) (t + 1 + i)).jumpTarget? (by omega) =
            some (SkipVertex.vertebra 2 (by omega) (t + i)) := by
          have : t + 1 + i = (t + i) + 1 := by omega
          rw [this]
          exact SkipVertex.jumpTarget?_vertebra (by omega) (t + i)
        rw [hjv] at hj
        simp only [Option.some.injEq] at hj
        subst hj
        exfalso
        apply hw_not
        rw [hround_eq, Finset.mem_union]
        cases i with
        | zero =>
          left
          simpa using hvt_mem_G
        | succ i =>
          right
          exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), by congr 1; omega⟩
    let E_round := (roundCertPoolInternal T n).filter
      (fun u ↦ u.predTarget ∉ roundCertPoolFinset T n)
    have hout_eq : outNeighborhoodFinset (sllsOut 2 (by omega)) (roundCertPoolFinset T n) =
        insert (Sum.inl vtm1) (E_round.image SkipVertex.predTarget) := by
      ext w
      rw [mem_outNeighborhoodFinset, Finset.mem_insert, Finset.mem_image]
      simp only [E_round, Finset.mem_filter, roundCertPoolFinset, Finset.mem_image]
      constructor
      · rintro ⟨hnot, x, ⟨u, hu, rfl⟩, hw⟩
        rw [← sllsDigraph_adj_iff_mem_out, sllsDigraph_adj_inl_iff] at hw
        rcases hw with rfl | ⟨u', hj, rfl⟩
        · exact Or.inr ⟨u, ⟨hu, hnot⟩, rfl⟩
        · left
          have hu'_not : u' ∉ roundCertPoolInternal T n := fun h ↦ hnot ⟨u', h, rfl⟩
          exact congrArg Sum.inl (hjump_out u hu u' hj hu'_not)
      · rintro (rfl | ⟨u, ⟨hu, hnot⟩, rfl⟩)
        · refine ⟨fun ⟨y, hy, heq⟩ ↦ hnot_vtm1 (Sum.inl.inj heq ▸ hy),
            Sum.inl (SkipVertex.vertebra 2 (by omega) t), ⟨_, hvt_mem, rfl⟩, ?_⟩
          rw [← sllsDigraph_adj_iff_mem_out, sllsDigraph_adj_inl_iff]
          right
          refine ⟨vtm1, ?_, rfl⟩
          have : t = (t - 1) + 1 := by omega
          conv_lhs => rw [this]
          exact SkipVertex.jumpTarget?_vertebra (by omega) (t - 1)
        · refine ⟨hnot, Sum.inl u, ⟨u, hu, rfl⟩, ?_⟩
          rw [← sllsDigraph_adj_iff_mem_out, sllsDigraph_adj_inl_iff]
          exact Or.inl rfl
    have hvtm1_not_img : Sum.inl vtm1 ∉ E_round.image SkipVertex.predTarget := by
      rw [Finset.mem_image]
      rintro ⟨u, _, heq⟩
      exact predTarget_ne_vertebra (by omega) u (t - 1) heq
    rw [hout_eq, Finset.card_insert_of_notMem hvtm1_not_img,
      Finset.card_image_of_injective _ (SkipVertex.predTarget_injective 2)]
    have hpred_eq_on_G : ∀ u : SkipVertex 2,
        u.predTarget ∈ roundCertPoolFinset T n ↔
          u.predTarget ∈ sllsCertPoolFinset 2 (by omega) n := by
      intro u
      cases hp : u.predInternal? with
      | none =>
        have h0 := SkipVertex.predInternal?_eq_none_iff.mp hp
        rw [SkipVertex.predTarget_of_level_zero h0]
        let uPos : ℕ+ := ⟨u.pos, u.pos_pos⟩
        exact iff_of_false (inr_not_mem_roundCertPoolFinset T n uPos)
          (inr_not_mem_sllsCertPoolFinset 2 (by omega) n uPos)
      | some p =>
        rw [SkipVertex.predTarget_of_predInternal hp, inl_mem_roundCertPoolFinset_iff,
          inl_mem_sllsCertPoolFinset_iff, hround_eq, hslls_eq, Finset.mem_union, Finset.mem_union]
        have hp_not_low : p ∉ S_low := by
          simp only [S_low, Finset.mem_image, Finset.mem_range]
          rintro ⟨j, _, hpeq⟩
          exact predTarget_ne_vertebra (by omega) u j
            (by rw [SkipVertex.predTarget_of_predInternal hp, hpeq])
        have hp_not_up : p ∉ S_up := by
          simp only [S_up, Finset.mem_image, Finset.mem_range]
          rintro ⟨i, _, hpeq⟩
          exact predTarget_ne_vertebra (by omega) u (t + 1 + i)
            (by rw [SkipVertex.predTarget_of_predInternal hp, hpeq])
        simp [hp_not_low, hp_not_up]
    have hlow_exposed : ∀ u ∈ S_low, u.predTarget ∉ sllsCertPoolFinset 2 (by omega) n := by
      intro u hu hmem
      simp only [S_low, Finset.mem_image, Finset.mem_range] at hu
      rcases hu with ⟨j, hj, rfl⟩
      cases hp : (SkipVertex.vertebra 2 (by omega) j).predInternal? with
      | none =>
        have h0 := SkipVertex.predInternal?_eq_none_iff.mp hp
        rw [SkipVertex.predTarget_of_level_zero h0] at hmem
        exact inr_not_mem_sllsCertPoolFinset 2 (by omega) n _ hmem
      | some p =>
        rw [SkipVertex.predTarget_of_predInternal hp, inl_mem_sllsCertPoolFinset_iff,
          mem_sllsCertPoolInternal_iff (by omega) hn] at hmem
        obtain ⟨hjpos, hppos, hplev⟩ := SkipVertex.predInternal?_eq_some_iff.mp hp
        simp only [SkipVertex.vertebra_pos, SkipVertex.vertebra_level] at hjpos hppos hplev
        rcases hmem with ⟨k, _, hpk⟩ | ⟨_, hgt, _⟩ | ⟨hlev_lt, hgt, _⟩
        · have : p.pos = 2 ^ k := by rw [hpk, SkipVertex.vertebra_pos]
          have : p.level = k := by rw [hpk, SkipVertex.vertebra_level]
          have hpow_inj : j = k := Nat.pow_right_injective (by omega) (hppos.symm.trans ‹_›)
          omega
        · have : 2 ^ j ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        · have hnest := (bounds_nest (b := 2) (by omega) n
            (show p.level + 1 ≤ t - 1 by omega)).1
          have : 2 ^ j ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
    have hup_exposed : ∀ u ∈ S_up, u.predTarget ∉ roundCertPoolFinset T n := by
      intro u hu hmem
      simp only [S_up, Finset.mem_image, Finset.mem_range] at hu
      rcases hu with ⟨i, hi, rfl⟩
      cases hp : (SkipVertex.vertebra 2 (by omega) (t + 1 + i)).predInternal? with
      | none =>
        have h0 := SkipVertex.predInternal?_eq_none_iff.mp hp
        simp only [SkipVertex.vertebra_level] at h0; omega
      | some p =>
        rw [SkipVertex.predTarget_of_predInternal hp, inl_mem_roundCertPoolFinset_iff,
          mem_roundCertPoolInternal_iff hn hnT] at hmem
        obtain ⟨_, hppos, hplev⟩ := SkipVertex.predInternal?_eq_some_iff.mp hp
        simp only [SkipVertex.vertebra_pos, SkipVertex.vertebra_level] at hppos hplev
        rcases hmem with ⟨k, _, _, hpk⟩ | ⟨hslls, _⟩
        · have hpos_k : p.pos = 2 ^ k := by rw [hpk, SkipVertex.vertebra_pos]
          have hlev_k : p.level = k := by rw [hpk, SkipVertex.vertebra_level]
          have hpow_inj : t + 1 + i = k :=
            Nat.pow_right_injective (by omega) (hppos.symm.trans hpos_k)
          omega
        · rw [mem_sllsCertPoolInternal_iff (by omega) hn] at hslls
          have hgt_pow : 2 ^ t < 2 ^ (t + 1 + i) := Nat.pow_lt_pow_right (by omega) (by omega)
          rcases hslls with ⟨k, hk, hpk⟩ | ⟨_, _, hle⟩ | ⟨hlev_lt, _, hle⟩
          · have hpos_k : p.pos = 2 ^ k := by rw [hpk, SkipVertex.vertebra_pos]
            have : 2 ^ k ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) hk
            omega
          · omega
          · have hnest := (bounds_nest (b := 2) (by omega) n (show p.level + 1 ≤ t by omega)).2
            have hUt := (bounds_at_generation (b := 2) (by omega) hn).2
            omega
    let E_G := G_n.filter (fun u ↦ u.predTarget ∉ sllsCertPoolFinset 2 (by omega) n)
    have hdisj_GL : Disjoint E_G S_low := by
      rw [Finset.disjoint_left]
      intro x hxG hxL
      simp only [E_G, G_n, Finset.mem_filter] at hxG
      simp only [S_low, Finset.mem_image, Finset.mem_range] at hxL
      rcases hxL with ⟨j, hj, rfl⟩
      exact hxG.1.2 j hj rfl
    have hdisj_GU : Disjoint E_G S_up := by
      rw [Finset.disjoint_left]
      intro x hxG hxU
      simp only [E_G, G_n, Finset.mem_filter] at hxG
      simp only [S_up, Finset.mem_image, Finset.mem_range] at hxU
      rcases hxU with ⟨i, _, rfl⟩
      have hx_slls := (mem_sllsCertPoolInternal_iff (by omega) hn _).mp hxG.1.1
      have hgt_pow : 2 ^ t < 2 ^ (t + 1 + i) := Nat.pow_lt_pow_right (by omega) (by omega)
      rcases hx_slls with ⟨k, hk, hxk⟩ | ⟨hlev, _, _⟩ | ⟨hlev, _, _⟩
      · have hlev_k : t + 1 + i = k := by simpa using congrArg SkipVertex.level hxk
        omega
      · simp only [SkipVertex.vertebra_level] at hlev; omega
      · simp only [SkipVertex.vertebra_level] at hlev; omega
    have hE_slls :
        (sllsCertPoolInternal 2 (by omega) n).filter
          (fun u ↦ u.predTarget ∉ sllsCertPoolFinset 2 (by omega) n) = E_G ∪ S_low := by
      rw [hslls_eq, Finset.filter_union]
      congr 1
      ext u; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hlow_exposed u
    have hE_round : E_round = E_G ∪ S_up := by
      simp only [E_round, hround_eq, Finset.filter_union]
      congr 1
      · ext u; simp only [E_G, Finset.mem_filter, hpred_eq_on_G]
      · ext u; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hup_exposed u
    have hcard_slls := slls2PositionalCert_card hn
    rw [sllsPositionalCert_card_eq_exposed 2 (by omega) n, hE_slls,
      Finset.card_union_of_disjoint hdisj_GL] at hcard_slls
    have hcard_low : S_low.card = t := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range t
      · intro i j hij; simpa using congrArg SkipVertex.level hij
    have hcard_up : S_up.card = T - t := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range (T - t)
      · intro i j hij
        have : t + 1 + i = t + 1 + j := by simpa using congrArg SkipVertex.level hij
        omega
    have hcard_G : E_G.card = t := by
      have : Nat.clog 2 n.val = t := rfl
      omega
    rw [hE_round, Finset.card_union_of_disjoint hdisj_GU, hcard_G, hcard_up]
    omega

/-! ### Inter-round linking (`main.tex:598`) -/

/-- Vertex type for inter-round timestamping (`main.tex:598`): `none` represents the final vertex
of the previous timestamping round, and `some v` represents a vertex of the current `SLLS_2`
round. -/
abbrev InterRoundVertex : Type := Option (SllsVertex 2)

/-- Inter-round `SLLS_2` digraph (`main.tex:598`): keeps all intra-round `SLLS_2` edges on
`some v` and adds an edge from each base vertex `some (Sum.inl (n, 0))` to the previous-round
anchor `none`. -/
def interRoundDigraph : Digraph InterRoundVertex where
  Adj
    | some u, some w => (sllsDigraph 2 (by omega)).Adj u w
    | some (Sum.inl v), none => v.level = 0
    | _, _ => False

/-- Finite out-neighbor `Finset` in `interRoundDigraph`. -/
def interRoundOut : InterRoundVertex → Finset InterRoundVertex
  | none => ∅
  | some (Sum.inr _) => ∅
  | some (Sum.inl v) =>
    if v.level = 0 then
      insert none ((sllsOut 2 (by omega) (Sum.inl v)).image some)
    else
      (sllsOut 2 (by omega) (Sum.inl v)).image some

/-- `interRoundOut` enumerates the exact out-neighbors of `interRoundDigraph`. -/
theorem interRoundDigraph_adj_iff_mem_out (u w : InterRoundVertex) :
    interRoundDigraph.Adj u w ↔ w ∈ interRoundOut u := by
  cases u with
  | none => simp [interRoundDigraph, interRoundOut]
  | some x =>
    cases x with
    | inr m =>
      cases w with
      | none => simp [interRoundDigraph, interRoundOut]
      | some y =>
        simp only [interRoundDigraph, interRoundOut, Finset.notMem_empty, iff_false]
        exact sllsDigraph_not_adj_inr 2 (by omega) m y
    | inl v =>
      cases w with
      | none =>
        simp only [interRoundDigraph, interRoundOut]
        split_ifs with h0 <;> simp [h0]
      | some y =>
        simp only [interRoundDigraph, interRoundOut, sllsDigraph_adj_iff_mem_out]
        split_ifs with h0 <;> simp

/-- Inter-round certificate pool for `n` in a round of length `N = 2 ^ T`. -/
noncomputable def interRoundCertPoolFinset (T : ℕ) (n : ℕ+) : Finset InterRoundVertex :=
  (roundCertPoolFinset T n).image some

/-- Every base vertex `(n, 0)` belongs to `roundCertPoolInternal T n`. -/
theorem base_mem_roundCertPoolInternal (T : ℕ) (n : ℕ+) (hnT : n.val ≤ 2 ^ T) :
    SkipVertex.base 2 n ∈ roundCertPoolInternal T n := by
  unfold roundCertPoolInternal
  split_ifs with hn1
  · subst hn1
    rw [List.mem_toFinset]
    exact List.mem_of_getLast?
      (sllsShortestPath_isShortestDipath 2 (by omega) (SkipVertex.base_one_le _)).1.2.2.1
  · rw [Finset.mem_union, List.mem_toFinset]
    left
    exact List.mem_of_getLast?
      (sllsShortestPath_isShortestDipath 2 (by omega) (base_le_vertebra_of_le hnT)).1.2.2.1

/-- Exact inter-round positional certificate size (`main.tex:598`): adding the edge from every
`(n, 0)` to the previous-round anchor increases the positional certificate size by exactly `1`,
yielding `T + 2 = ⌈log_2 N⌉ + 2` hashes (optimal by Buldas–Lipmaa–Schoenmakers 2000). -/
theorem interRoundPositionalCert_card (T : ℕ) {n : ℕ+} (hnT : n.val ≤ 2 ^ T) :
    (outNeighborhoodFinset interRoundOut (interRoundCertPoolFinset T n)).card = T + 2 := by
  have hout_eq : outNeighborhoodFinset interRoundOut (interRoundCertPoolFinset T n) =
      insert none ((outNeighborhoodFinset (sllsOut 2 (by omega))
        (roundCertPoolFinset T n)).image some) := by
    ext w
    rw [mem_outNeighborhoodFinset, Finset.mem_insert, Finset.mem_image]
    simp only [interRoundCertPoolFinset, Finset.mem_image]
    constructor
    · rintro ⟨hnot, u, ⟨x, hx, rfl⟩, hw⟩
      cases w with
      | none => exact Or.inl rfl
      | some y =>
        right
        refine ⟨y, ?_, rfl⟩
        rw [mem_outNeighborhoodFinset]
        refine ⟨fun hy ↦ hnot ⟨y, hy, rfl⟩, x, hx, ?_⟩
        rw [← interRoundDigraph_adj_iff_mem_out] at hw
        exact (sllsDigraph_adj_iff_mem_out 2 (by omega) x y).mp hw
    · rintro (rfl | ⟨y, hy, rfl⟩)
      · refine ⟨by simp, some (Sum.inl (SkipVertex.base 2 n)),
          ⟨Sum.inl (SkipVertex.base 2 n),
            (inl_mem_roundCertPoolFinset_iff T n _).mpr (base_mem_roundCertPoolInternal T n hnT),
            rfl⟩, ?_⟩
        rw [← interRoundDigraph_adj_iff_mem_out]
        simp [interRoundDigraph]
      · rw [mem_outNeighborhoodFinset] at hy
        rcases hy with ⟨hy_not, x, hx, hxy⟩
        refine ⟨fun ⟨z, hz, heq⟩ ↦ hy_not (Option.some.inj heq ▸ hz), some x, ⟨x, hx, rfl⟩, ?_⟩
        rw [← interRoundDigraph_adj_iff_mem_out]
        exact (sllsDigraph_adj_iff_mem_out 2 (by omega) x y).mpr hxy
  rw [hout_eq, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Option.some_injective (SllsVertex 2)),
    roundPositionalCert_card T hnT]

/-- In `interRoundDigraph`, every intra-round shortest path between base vertices `b` and `a`
(`1 ≤ a < b ≤ 2 ^ T`) is contained in `interRoundCertPoolFinset T a ∪ interRoundCertPoolFinset T b`
(`main.tex:598`). -/
theorem interRoundCertPool_contains_shortestPath (T : ℕ) {a b : ℕ+} (hab : a < b)
    (hbT : b.val ≤ 2 ^ T) :
    ∃ p, IsShortestDipath interRoundDigraph
        (some (Sum.inl (SkipVertex.base 2 b)))
        (some (Sum.inl (SkipVertex.base 2 a))) p ∧
      ∀ v ∈ p, v ∈ interRoundCertPoolFinset T a ∪ interRoundCertPoolFinset T b := by
  let q : List (SllsVertex 2) :=
    (sllsShortestPath 2 (by omega) (SkipVertex.base 2 b) (SkipVertex.base 2 a)).map Sum.inl
  have hle_base : SkipVertex.base 2 a ≤ SkipVertex.base 2 b := by
    rw [SkipVertex.le_iff]
    exact Or.inl (by simpa using hab)
  have hq_short : IsShortestDipath (sllsDigraph 2 (by omega))
      (Sum.inl (SkipVertex.base 2 b)) (Sum.inl (SkipVertex.base 2 a)) q :=
    sllsShortestPath_lift_isShortestDipath 2 (by omega) hle_base
  have hq_mem := roundCertPool_contains_shortestPath T hab hbT
  have chain_map_iff : ∀ l : List (SllsVertex 2),
      (l.map some).IsChain interRoundDigraph.Adj ↔ l.IsChain (sllsDigraph 2 (by omega)).Adj := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      cases xs with
      | nil => simp
      | cons y ys =>
        simp only [List.map_cons, List.isChain_cons_cons] at ih ⊢
        exact and_congr Iff.rfl ih
  have lift_dipath : ∀ {u w : SllsVertex 2} {r : List (SllsVertex 2)},
      (sllsDigraph 2 (by omega)).IsDipath u w r →
        interRoundDigraph.IsDipath (some u) (some w) (r.map some) := by
    intro u w r hr
    refine ⟨hr.1.map (Option.some_injective _), ?_, ?_, ?_⟩
    · rw [List.head?_map, hr.2.1]; rfl
    · rw [List.getLast?_map, hr.2.2.1]; rfl
    · exact (chain_map_iff r).mpr hr.2.2.2
  have unlift_dipath : ∀ {u w : SllsVertex 2} {r : List InterRoundVertex},
      interRoundDigraph.IsDipath (some u) (some w) r →
        ∃ r₀ : List (SllsVertex 2), r = r₀.map some ∧
          (sllsDigraph 2 (by omega)).IsDipath u w r₀ := by
    intro u w r hr
    have hnone_not_mem : ∀ {s : InterRoundVertex} {l : List InterRoundVertex},
        interRoundDigraph.IsDipath s (some w) l → none ∉ l := by
      intro s l hl
      induction l generalizing s with
      | nil => simp
      | cons x xs ih =>
        cases xs with
        | nil =>
          have hx : x = some w := Option.some.inj hl.2.2.1
          simp [hx]
        | cons y ys =>
          rw [isDipath_cons_cons_iff] at hl
          rcases hl with ⟨rfl, _, hxy, hrest⟩
          rw [List.mem_cons, not_or]
          refine ⟨?_, ih hrest⟩
          rintro rfl
          exact hxy
    have hno : none ∉ r := hnone_not_mem hr
    have hmap : ∃ r₀ : List (SllsVertex 2), r = r₀.map some := by
      clear hr hnone_not_mem
      induction r with
      | nil => exact ⟨[], rfl⟩
      | cons x xs ih =>
        cases x with
        | none => exact absurd (by simp) hno
        | some v =>
          obtain ⟨r₀, hr₀⟩ := ih (fun h ↦ hno (List.mem_cons_of_mem _ h))
          exact ⟨v :: r₀, by simp [hr₀]⟩
    obtain ⟨r₀, rfl⟩ := hmap
    refine ⟨r₀, rfl, ?_, ?_, ?_, ?_⟩
    · exact hr.1.of_map
    · have h1 := hr.2.1; rw [List.head?_map] at h1
      cases h : r₀.head? with
      | none => simp [h] at h1
      | some x => rw [h] at h1; simp only [Option.map_some, Option.some.injEq] at h1; rw [h1]
    · have h2 := hr.2.2.1; rw [List.getLast?_map] at h2
      cases h : r₀.getLast? with
      | none => simp [h] at h2
      | some x => rw [h] at h2; simp only [Option.map_some, Option.some.injEq] at h2; rw [h2]
    · exact (chain_map_iff r₀).mp hr.2.2.2
  refine ⟨q.map some, ⟨lift_dipath hq_short.1, fun r hr ↦ ?_⟩, fun v hv ↦ ?_⟩
  · obtain ⟨r₀, rfl, hr₀⟩ := unlift_dipath hr
    simpa [List.length_map] using hq_short.2 r₀ hr₀
  · rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩
    rcases hq_mem x hx with hxa | hxb
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem some (Finset.mem_coe.mp hxa))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem some (Finset.mem_coe.mp hxb))

end Papers.arxiv_2308_15058
