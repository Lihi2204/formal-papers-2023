module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Laakkonen, Konstantinos
   Meichanetzidis, John van de Wetering, "Picturing Counting Reductions with the ZH-Calculus",
   arXiv:2304.02524, https://arxiv.org/abs/2304.02524, DOI: https://doi.org/10.4204/EPTCS.384.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02524.PerfMatchZWIncZ3

/-!
# Appendix C (Part 1d): Full Vertex Incidence Lists of `zwCoreGraph`

This module completes the `incEdgeIdxs (zwCoreEdges Cs) u` permutation characterizations for all
remaining vertex families: negation vertices (`incZWEdges_neg`), `Z_3`-gadget vertices
(`incZWEdges_z3`), `diag(1, 2)` chain vertices (`incZWEdges_diag`), `Z_1`-merge vertices
(`incZWEdges_merge`), and the closing vertices `vpre` / `vpre + 1` (`incZWEdges_vpre`,
`incZWEdges_vpre_succ`).
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL

/-! ### 4. `diag(1, 2)` Chain Vertices (`incZWEdges_diag`) -/

private lemma zwDiagV_inj {Cs : CNF ℕ} {d₁ s₁ r₁ d₂ s₂ r₂ : ℕ}
    (hs₁ : s₁ ≤ (zwFlatLits Cs).length) (hs₂ : s₂ ≤ (zwFlatLits Cs).length)
    (hr₁ : r₁ < 6) (hr₂ : r₂ < 6) (heq : zwDiagV Cs d₁ s₁ r₁ = zwDiagV Cs d₂ s₂ r₂) :
    d₁ = d₂ ∧ s₁ = s₂ ∧ r₁ = r₂ := by
  rw [zwDiagV_def, zwDiagV_def] at heq
  set B := 6 * ((zwFlatLits Cs).length + 1)
  have hB : 0 < B := by positivity
  have hsum : B * d₁ + (6 * s₁ + r₁) = B * d₂ + (6 * s₂ + r₂) := by
    simpa [B, add_assoc] using heq
  have h1 : 6 * s₁ + r₁ < B := by dsimp only [B]; omega
  have h2 : 6 * s₂ + r₂ < B := by dsimp only [B]; omega
  have hmod := congrArg (· % B) hsum
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
  have hs_eq : s₁ = s₂ := by omega
  have hr_eq : r₁ = r₂ := by omega
  have hd_mul : B * d₁ = B * d₂ := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_left hB hd_mul, hs_eq, hr_eq⟩

private lemma zwVarPort_eq_zwDiagV_iff {Cs : CNF ℕ}
    (d : Fin (zwNumZ2 (zwFlatLits Cs))) (s : Fin ((zwFlatLits Cs).length + 1)) (r : Fin 6)
    {e' : ℕ} (he' : e' < (zwFlatLits Cs).length) :
    zwVarPort Cs e' = zwDiagV Cs d.1 s.1 r.1 ↔
      ∃ hd1 : d.1 < (zwOneOccs (zwFlatLits Cs)).length,
        s.1 = 0 ∧ r.1 = 0 ∧ e' = (zwOneOccs (zwFlatLits Cs))[d.1]'hd1 := by
  let lits := zwFlatLits Cs
  let oneOccs := zwOneOccs lits
  have hm := zwBase_mono Cs
  constructor
  · intro heq
    rcases zwVarPort_cases Cs he' with ⟨he_one, hp, _, _⟩ | ⟨_, _, _, _, _, hb, ht⟩ |
        ⟨_, hp, _, ht⟩
    · rw [hp] at heq
      obtain ⟨hd_eq, hs0, hr0⟩ := zwDiagV_inj (Nat.zero_le _) (Nat.lt_succ_iff.mp s.2)
        (by omega : 0 < 6) r.2 heq
      have hd1 : d.1 < oneOccs.length := by rw [← hd_eq]; exact zwFilterIdx_lt_raw he_one
      exact ⟨hd1, hs0.symm, hr0.symm,
        (zw_sorted_filter_lt_iff (zw_pairwise_filter_range _ _) he_one ⟨d.1, hd1⟩).mp hd_eq⟩
    · have := zwDiagV_lt_zwBaseMerge Cs d.2 (Nat.lt_succ_iff.mp s.2) r.2
      rw [zwDiagV_def] at *; omega
    · rw [zwDiagV_def] at *; omega
  · rintro ⟨hd1, hs0, hr0, rfl⟩
    have he_mem : oneOccs[d.1]'hd1 ∈ oneOccs := List.getElem_mem hd1
    obtain ⟨_, hp_emp, hn_emp⟩ := mem_zwOneOccs.mp he_mem
    have hidx : zwFilterIdx oneOccs (oneOccs[d.1]'hd1) = d.1 :=
      (zw_sorted_filter_lt_iff (zw_pairwise_filter_range _ _) he_mem ⟨d.1, hd1⟩).mpr rfl
    rw [zwVarPort_def]
    simp [lits, oneOccs, hp_emp, hn_emp, hidx, hs0, hr0]

private lemma zwZ1Ports_getElem_eq_zwDiagV_iff {Cs : CNF ℕ}
    (d : Fin (zwNumZ2 (zwFlatLits Cs))) (s : Fin ((zwFlatLits Cs).length + 1)) (r : Fin 6)
    {p : ℕ} (hp : p < (zwFlatLits Cs).length) :
    (zwZ1Ports Cs)[p]'(by rw [zwZ1Ports_length]; exact hp) = zwDiagV Cs d.1 s.1 r.1 ↔
      d.1 < (zwOneOccs (zwFlatLits Cs)).length ∧
        s.1 = (zwFlatLits Cs).length ∧ r.1 = 1 ∧ p = d.1 := by
  let lits := zwFlatLits Cs
  let oneOccs := zwOneOccs lits
  let nonFirst := zwNonFirstOccs lits
  let lastMulti := zwLastMultiOccs lits
  have hsum := (zw_nOne_add_nMulti_add_c_eq lits).2
  let l1 := (List.range oneOccs.length).map fun idx ↦ zwDiagV Cs idx lits.length 1
  let l2 := (List.range lastMulti.length).map fun idx ↦
    zwZ3V Cs (zwFilterIdx nonFirst (lastMulti.getD idx 0)) 1
  let l3 := (List.range nonFirst.length).map fun k' ↦ zwZ3V Cs k' 3
  have hz_eq : zwZ1Ports Cs = (l1 ++ l2) ++ l3 := rfl
  have hl1 : l1.length = oneOccs.length := by simp [l1]
  have hl2 : l2.length = lastMulti.length := by simp [l2]
  by_cases hp1 : p < oneOccs.length
  · have hget : (zwZ1Ports Cs)[p]'(by rw [zwZ1Ports_length]; exact hp) =
        zwDiagV Cs p lits.length 1 := by
      simp only [hz_eq]
      rw [List.getElem_append_left (by simp [hl1, hl2]; omega),
          List.getElem_append_left (by simp [hl1, hp1])]
      simp [l1]
    rw [hget]
    constructor
    · intro h
      obtain ⟨hd, hs, hr⟩ := zwDiagV_inj le_rfl (Nat.lt_succ_iff.mp s.2)
        (by omega : 1 < 6) r.2 h
      exact ⟨hd ▸ hp1, hs.symm, hr.symm, hd⟩
    · rintro ⟨_, hs, hr, rfl⟩; rw [hs, hr]
  · have hlt_diag : (zwZ1Ports Cs)[p]'(by rw [zwZ1Ports_length]; exact hp) < zwBaseDiag Cs := by
      by_cases hp2 : p < oneOccs.length + lastMulti.length
      · have hget : (zwZ1Ports Cs)[p]'(by rw [zwZ1Ports_length]; exact hp) =
            zwZ3V Cs (zwFilterIdx nonFirst (lastMulti.getD (p - oneOccs.length) 0)) 1 := by
          simp only [hz_eq]
          rw [List.getElem_append_left (by simp [hl1, hl2]; omega),
              List.getElem_append_right (by simp [hl1]; omega)]
          simp [l2, hl1, (by omega : p - oneOccs.length < lastMulti.length)]
        rw [hget]
        have hidx_lm : p - oneOccs.length < lastMulti.length := by omega
        have hlm_nf : lastMulti[p - oneOccs.length]'hidx_lm ∈ nonFirst :=
          mem_zwNonFirstOccs.mpr ⟨(mem_zwLastMultiOccs.mp (List.getElem_mem hidx_lm)).1,
            (mem_zwLastMultiOccs.mp (List.getElem_mem hidx_lm)).2.1⟩
        rw [List.getD_eq_getElem _ 0 hidx_lm]
        exact zwZ3V_lt_zwBaseDiag Cs (zwFilterIdx_lt_raw hlm_nf) (by omega : 1 < 8)
      · have hp3 : p - (oneOccs.length + lastMulti.length) < nonFirst.length := by
          dsimp only [oneOccs, lastMulti, nonFirst, lits] at *; omega
        have hget : (zwZ1Ports Cs)[p]'(by rw [zwZ1Ports_length]; exact hp) =
            zwZ3V Cs (p - (oneOccs.length + lastMulti.length)) 3 := by
          simp only [hz_eq]; rw [List.getElem_append_right (by simp [hl1, hl2]; omega)]
          simp [l3, hl1, hl2]
        rw [hget]; exact zwZ3V_lt_zwBaseDiag Cs hp3 (by omega : 3 < 8)
    constructor
    · intro h; rw [zwDiagV_def] at h; omega
    · rintro ⟨hd1, _, _, rfl⟩; dsimp only [oneOccs, lits] at hp1; omega

/-- Canonical incident-edge list for vertex `(d, s, r)` of `diag(1,2)`. -/
@[expose]
def zwDiagIncidentList (Cs : CNF ℕ) (hL : 0 < (zwFlatLits Cs).length)
    (d : Fin (zwNumZ2 (zwFlatLits Cs))) (s : Fin ((zwFlatLits Cs).length + 1)) (r : Fin 6) :
    List (ZWEdgeIdx Cs) :=
  match r.1 with
  | 0 =>
      [if _hs0 : s.1 = 0 then zwDiagStartEdge Cs d else .e5 d ⟨s.1 - 1, by omega⟩,
       .e4 d s ⟨0, by omega⟩]
  | 1 =>
      [if hsL : s.1 < (zwFlatLits Cs).length then .e5 d ⟨s.1, hsL⟩ else zwDiagEndEdge Cs hL d,
       .e4 d s ⟨1, by omega⟩]
  | 2 => [.e4 d s ⟨0, by omega⟩, .e4 d s ⟨2, by omega⟩, .e4 d s ⟨3, by omega⟩]
  | 3 => [.e4 d s ⟨1, by omega⟩, .e4 d s ⟨2, by omega⟩, .e4 d s ⟨4, by omega⟩]
  | 4 => [.e4 d s ⟨4, by omega⟩, .e4 d s ⟨5, by omega⟩]
  | _ => [.e4 d s ⟨3, by omega⟩, .e4 d s ⟨5, by omega⟩]

lemma zwDiagIncidentList_def (Cs : CNF ℕ) (hL : 0 < (zwFlatLits Cs).length)
    (d : Fin (zwNumZ2 (zwFlatLits Cs))) (s : Fin ((zwFlatLits Cs).length + 1)) (r : Fin 6) :
    zwDiagIncidentList Cs hL d s r =
      match r.1 with
      | 0 =>
          [if _hs0 : s.1 = 0 then zwDiagStartEdge Cs d else .e5 d ⟨s.1 - 1, by omega⟩,
           .e4 d s ⟨0, by omega⟩]
      | 1 =>
          [if hsL : s.1 < (zwFlatLits Cs).length then .e5 d ⟨s.1, hsL⟩ else zwDiagEndEdge Cs hL d,
           .e4 d s ⟨1, by omega⟩]
      | 2 => [.e4 d s ⟨0, by omega⟩, .e4 d s ⟨2, by omega⟩, .e4 d s ⟨3, by omega⟩]
      | 3 => [.e4 d s ⟨1, by omega⟩, .e4 d s ⟨2, by omega⟩, .e4 d s ⟨4, by omega⟩]
      | 4 => [.e4 d s ⟨4, by omega⟩, .e4 d s ⟨5, by omega⟩]
      | _ => [.e4 d s ⟨3, by omega⟩, .e4 d s ⟨5, by omega⟩] := rfl

private lemma zwDiagIncidentList_nodup (Cs : CNF ℕ) (hL : 0 < (zwFlatLits Cs).length)
    (d : Fin (zwNumZ2 (zwFlatLits Cs))) (s : Fin ((zwFlatLits Cs).length + 1)) (r : Fin 6) :
    (zwDiagIncidentList Cs hL d s r).Nodup := by
  rcases r with ⟨r, hr⟩
  interval_cases r <;> dsimp only [zwDiagIncidentList]
  · refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
    simp only [List.mem_singleton]; split_ifs
    · rw [zwDiagStartEdge_def]; dsimp only; split_ifs
      · rw [zwPosOrNegEdge_def]; dsimp only; split_ifs <;> simp
      all_goals simp
    · simp
  · refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
    simp only [List.mem_singleton]; split_ifs
    · simp
    · rw [zwDiagEndEdge_def]; dsimp only; split_ifs
      · rw [zwZ1PortEdge_def]; split_ifs <;> simp
      all_goals simp
  all_goals simp [List.nodup_cons]

private lemma mem_zwDiagIncidentList_other {Cs : CNF ℕ} (hL : 0 < (zwFlatLits Cs).length)
    {d : Fin (zwNumZ2 (zwFlatLits Cs))} {s : Fin ((zwFlatLits Cs).length + 1)} {r : Fin 6}
    {x : ZWEdgeIdx Cs} (h4 : ∀ d' s' r', x ≠ .e4 d' s' r') (h5 : ∀ d' s', x ≠ .e5 d' s') :
    x ∈ zwDiagIncidentList Cs hL d s r ↔
      (r.1 = 0 ∧ s.1 = 0 ∧ x = zwDiagStartEdge Cs d) ∨
      (r.1 = 1 ∧ s.1 = (zwFlatLits Cs).length ∧ x = zwDiagEndEdge Cs hL d) := by
  rcases r with ⟨r, hr⟩
  interval_cases r <;> dsimp only [zwDiagIncidentList] <;>
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
  · split_ifs with hs0 <;> simp [h4, h5, hs0]
  · split_ifs with hsL
    · simp [h4, h5, Nat.ne_of_lt hsL]
    · have hs_eq : s.1 = (zwFlatLits Cs).length := by have := s.2; omega
      simp [h4, hs_eq]
  all_goals
    refine ⟨fun h ↦ False.elim ?_, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega⟩
    first
      | (rcases h with h | h | h <;> exact absurd h (h4 _ _ _))
      | (rcases h with h | h <;> exact absurd h (h4 _ _ _))

private lemma not_mem_zwDiagIncidentList {Cs : CNF ℕ} {hL : 0 < (zwFlatLits Cs).length}
    {d : Fin (zwNumZ2 (zwFlatLits Cs))} {s : Fin ((zwFlatLits Cs).length + 1)} {r : Fin 6}
    {x : ZWEdgeIdx Cs} (h1 : ∀ e', x ≠ .e1 e') (h2 : ∀ idx, x ≠ .e2 idx)
    (h4 : ∀ d' s' r', x ≠ .e4 d' s' r') (h5 : ∀ d' s', x ≠ .e5 d' s')
    (h6 : ∀ k r', x ≠ .e6 k r') (h7 : ∀ f r', x ≠ .e7 f r')
    (h9 : ∀ j r', x ≠ .e9 j r') (h10 : ∀ r', x ≠ .e10 r') :
    x ∉ zwDiagIncidentList Cs hL d s r := by
  rw [mem_zwDiagIncidentList_other hL h4 h5]
  rintro (⟨_, _, h⟩ | ⟨_, _, h⟩)
  · exact absurd h (zwDiagStartEdge_ne h1 h2 h6 h7)
  · exact absurd h (zwDiagEndEdge_ne h6 h7 h9 h10)

private lemma zwDiagStartEdge_eq_e1_iff {Cs : CNF ℕ}
    {d : Fin (zwNumZ2 (zwFlatLits Cs))} {e : Fin (zwFlatLits Cs).length} :
    zwDiagStartEdge Cs d = .e1 e ↔
      ∃ hd1 : d.1 < (zwOneOccs (zwFlatLits Cs)).length,
        ((zwFlatLits Cs).getD e.1 (0, false)).2 = true ∧
        e.1 = (zwOneOccs (zwFlatLits Cs))[d.1]'hd1 := by
  rw [zwDiagStartEdge_def]; dsimp only; split_ifs with hd1 hd2
  · rw [zwPosOrNegEdge_eq_e1_iff, Fin.ext_iff]
    exact ⟨fun ⟨hp, he⟩ ↦ ⟨hd1, by dsimp only at he; rw [← he]; exact hp, he.symm⟩,
      fun ⟨_, hp, he⟩ ↦ ⟨by dsimp only; rw [← he]; exact hp, he.symm⟩⟩
  · exact ⟨nofun, fun ⟨h, _⟩ ↦ absurd h hd1⟩
  · exact ⟨nofun, fun ⟨h, _⟩ ↦ absurd h hd1⟩

private lemma zwDiagStartEdge_eq_e2_iff {Cs : CNF ℕ}
    {d : Fin (zwNumZ2 (zwFlatLits Cs))} {idx : Fin (zwNegOccs (zwFlatLits Cs)).length} :
    zwDiagStartEdge Cs d = .e2 idx ↔
      ∃ hd1 : d.1 < (zwOneOccs (zwFlatLits Cs)).length,
        ((zwFlatLits Cs).getD ((zwNegOccs (zwFlatLits Cs))[idx.1]'idx.2) (0, false)).2 = false ∧
        (zwNegOccs (zwFlatLits Cs))[idx.1]'idx.2 = (zwOneOccs (zwFlatLits Cs))[d.1]'hd1 := by
  rw [zwDiagStartEdge_def]; dsimp only; split_ifs with hd1 hd2
  · rw [zwPosOrNegEdge_eq_e2_iff]
    exact ⟨fun ⟨hp, he⟩ ↦ ⟨hd1, by dsimp only at he; rw [← he]; exact hp, he.symm⟩,
      fun ⟨_, hp, he⟩ ↦ ⟨by dsimp only; rw [← he]; exact hp, he.symm⟩⟩
  · exact ⟨nofun, fun ⟨h, _⟩ ↦ absurd h hd1⟩
  · exact ⟨nofun, fun ⟨h, _⟩ ↦ absurd h hd1⟩

private lemma zwDiagEndEdge_eq_e9_iff {Cs : CNF ℕ} {hL : 0 < (zwFlatLits Cs).length}
    {d : Fin (zwNumZ2 (zwFlatLits Cs))} {j : Fin ((zwFlatLits Cs).length - 1)} {r' : Fin 2} :
    zwDiagEndEdge Cs hL d = .e9 j r' ↔
      d.1 < (zwOneOccs (zwFlatLits Cs)).length ∧ (zwFlatLits Cs).length ≠ 1 ∧
      ((d.1 = 0 ∧ j.1 = 0 ∧ r'.1 = 0) ∨ (d.1 ≠ 0 ∧ j.1 + 1 = d.1 ∧ r'.1 = 1)) := by
  rw [zwDiagEndEdge_def]; by_cases hd1 : d.1 < (zwOneOccs (zwFlatLits Cs)).length
  · conv_lhs => simp only [eq_true hd1, ↓reduceDIte]
    rw [zwZ1PortEdge_eq_e9_iff]; exact ⟨fun h ↦ ⟨hd1, h⟩, fun h ↦ h.2⟩
  · conv_lhs => simp only [eq_false hd1, ↓reduceDIte]
    split_ifs <;> exact ⟨nofun, fun h ↦ absurd h.1 hd1⟩

private lemma zwDiagEndEdge_eq_e10_iff {Cs : CNF ℕ} {hL : 0 < (zwFlatLits Cs).length}
    {d : Fin (zwNumZ2 (zwFlatLits Cs))} {r' : Fin (if zwVpre Cs % 2 == 0 then 2 else 1)} :
    zwDiagEndEdge Cs hL d = .e10 r' ↔
      d.1 < (zwOneOccs (zwFlatLits Cs)).length ∧ (zwFlatLits Cs).length = 1 ∧ r'.1 = 0 := by
  rw [zwDiagEndEdge_def]; by_cases hd1 : d.1 < (zwOneOccs (zwFlatLits Cs)).length
  · conv_lhs => simp only [eq_true hd1, ↓reduceDIte]
    rw [zwZ1PortEdge_eq_e10_iff]; exact ⟨fun h ↦ ⟨hd1, h⟩, fun h ↦ h.2⟩
  · conv_lhs => simp only [eq_false hd1, ↓reduceDIte]
    split_ifs <;> exact ⟨nofun, fun h ↦ absurd h.1 hd1⟩

/-- `diag(1, 2)` chain vertex incidence characterization. -/
theorem incZWEdges_diag {Cs : CNF ℕ} (hCs : Cs ≠ []) (hne : ∀ cl ∈ Cs, cl ≠ [])
    (d : Fin (zwNumZ2 (zwFlatLits Cs))) (s : Fin ((zwFlatLits Cs).length + 1)) (r : Fin 6) :
    (incEdgeIdxs (zwCoreEdges Cs) (zwDiagV Cs d.1 s.1 r.1)).Perm
      ((zwDiagIncidentList Cs (zwFlatLits_pos_of_ne_nil hCs hne) d s r).map
        (zwEdgeFinEquiv Cs).symm) := by
  let lits := zwFlatLits Cs
  let oneOccs := zwOneOccs lits
  let nonFirst := zwNonFirstOccs lits
  have hL := zwFlatLits_pos_of_ne_nil hCs hne
  have hm := zwBase_mono Cs
  have hu_ge : zwBaseDiag Cs ≤ zwDiagV Cs d.1 s.1 r.1 := by rw [zwDiagV_def]; omega
  have hu_lt : zwDiagV Cs d.1 s.1 r.1 < zwBaseMerge Cs :=
    zwDiagV_lt_zwBaseMerge Cs d.2 (Nat.lt_succ_iff.mp s.2) r.2
  refine incZWEdges_of_nodup_iff (zwDiagIncidentList_nodup Cs hL d s r) ?_
  intro x
  rcases x with e | idx | ⟨k, r'⟩ | ⟨d', s', r'⟩ | ⟨d', s'⟩ | ⟨k, r'⟩ | ⟨f, r'⟩ |
    ⟨j, r'⟩ | ⟨j, r'⟩ | r'
  · have hb := zwEdgeEval_e1_bounds e
    rw [mem_zwDiagIncidentList_other hL (by simp) (by simp)]
    rw [zwEdgeEval_e1] at hb ⊢
    by_cases hpol : (lits.getD e.1 (0, false)).2
    · have hpol' : ((zwFlatLits Cs).getD e.1 (0, false)).2 = true := hpol
      simp only [hpol', ↓reduceIte] at hb ⊢
      have hiff := zwVarPort_eq_zwDiagV_iff d s r e.2
      constructor
      · rintro (heq | heq)
        · omega
        · obtain ⟨hd1, hs0, hr0, he_eq⟩ := hiff.mp heq
          refine Or.inl ⟨hr0, hs0, ?_⟩; rw [eq_comm, zwDiagStartEdge_eq_e1_iff]
          exact ⟨hd1, hpol', he_eq⟩
      · rintro (⟨hr0, hs0, h0⟩ | ⟨_, _, h1'⟩)
        · right; rw [eq_comm, zwDiagStartEdge_eq_e1_iff] at h0
          exact hiff.mpr ⟨h0.1, hs0, hr0, h0.2.2⟩
        · exact absurd h1' (zwDiagEndEdge_ne (by simp) (by simp) (by simp) (by simp))
    · have hpol' : ((zwFlatLits Cs).getD e.1 (0, false)).2 = false := Bool.eq_false_iff.mpr hpol
      have hidx := zwFilterIdx_lt_raw (mem_zwNegOccs.mpr ⟨e.2, hpol'⟩)
      simp only [hpol', Bool.false_eq_true, ↓reduceIte] at hb ⊢
      constructor
      · rintro (heq | heq) <;> · rw [zwBaseZ3_def] at hm; omega
      · rintro (⟨_, _, h0⟩ | ⟨_, _, h1'⟩)
        · rw [eq_comm, zwDiagStartEdge_eq_e1_iff] at h0; exact absurd h0.2.1 hpol
        · exact absurd h1' (zwDiagEndEdge_ne (by simp) (by simp) (by simp) (by simp))
  · have hb := zwEdgeEval_e2_bounds idx
    rw [mem_zwDiagIncidentList_other hL (by simp) (by simp)]
    have hmem : (zwNegOccs lits).getD idx.1 0 ∈ zwNegOccs lits :=
      List.getD_eq_getElem _ 0 idx.2 ▸ List.getElem_mem idx.2
    obtain ⟨he_lt, he_pol⟩ := mem_zwNegOccs.mp hmem
    have he_eq_neg : (zwNegOccs lits)[idx.1]'idx.2 = (zwNegOccs lits).getD idx.1 0 :=
      (List.getD_eq_getElem _ 0 idx.2).symm
    have hiff := zwVarPort_eq_zwDiagV_iff d s r he_lt
    rw [zwEdgeEval_e2] at hb ⊢
    constructor
    · rintro (heq | heq)
      · omega
      · obtain ⟨hd1, hs0, hr0, he_eq⟩ := hiff.mp heq
        refine Or.inl ⟨hr0, hs0, ?_⟩; rw [eq_comm, zwDiagStartEdge_eq_e2_iff]
        exact ⟨hd1, by dsimp only [lits] at he_eq_neg he_pol; rw [he_eq_neg]; exact he_pol,
          by dsimp only [lits] at he_eq_neg; rw [he_eq_neg, he_eq]⟩
    · rintro (⟨hr0, hs0, h0⟩ | ⟨_, _, h1'⟩)
      · right; rw [eq_comm, zwDiagStartEdge_eq_e2_iff] at h0
        exact hiff.mpr ⟨h0.1, hs0, hr0, by dsimp only [lits] at he_eq_neg; rw [← he_eq_neg, h0.2.2]⟩
      · exact absurd h1' (zwDiagEndEdge_ne (by simp) (by simp) (by simp) (by simp))
  · have hb := zwEdgeEval_e3_bounds k r'
    exact ⟨fun h ↦ by rcases h with h | h <;> omega,
      fun h ↦ absurd h (not_mem_zwDiagIncidentList (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp))⟩
  · constructor
    · intro h
      have hds : d' = d ∧ s' = s := by
        rcases r' with ⟨r', hr'⟩; interval_cases r' <;> simp only [zwEdgeEval_e4] at h <;>
          rcases h with h | h <;> exact (fun ⟨hd, hs, _⟩ ↦ ⟨Fin.ext hd, Fin.ext hs⟩)
            (zwDiagV_inj (Nat.lt_succ_iff.mp s'.2) (Nat.lt_succ_iff.mp s.2) (by omega) r.2 h)
      obtain ⟨rfl, rfl⟩ := hds
      rcases r' with ⟨r', hr'⟩; interval_cases r' <;> simp only [zwEdgeEval_e4] at h <;>
        rcases h with h | h <;>
        · have hr_eq := (zwDiagV_inj (Nat.lt_succ_iff.mp s'.2) (Nat.lt_succ_iff.mp s'.2)
            (by omega) r.2 h).2.2
          rw [(Fin.ext hr_eq.symm : r = ⟨_, by omega⟩)]; simp [zwDiagIncidentList]
    · intro hx
      rcases r with ⟨r, hr⟩; interval_cases r <;> dsimp only [zwDiagIncidentList] at hx <;>
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      · rcases hx with h0 | h1'
        · by_cases hs0 : s.1 = 0
          · simp only [eq_true hs0, ↓reduceDIte] at h0
            exact absurd h0 (zwDiagStartEdge_ne (by simp) (by simp) (by simp) (by simp))
          · simp only [eq_false hs0, ↓reduceDIte] at h0; cases h0
        · cases h1'; simp [zwEdgeEval_e4]
      · rcases hx with h0 | h1'
        · by_cases hsL : s.1 < (zwFlatLits Cs).length
          · simp only [eq_true hsL, ↓reduceDIte] at h0; cases h0
          · simp only [eq_false hsL, ↓reduceDIte] at h0
            exact absurd h0 (zwDiagEndEdge_ne (by simp) (by simp) (by simp) (by simp))
        · cases h1'; simp [zwEdgeEval_e4]
      · rcases hx with h | h | h <;> · cases h; simp [zwEdgeEval_e4]
      · rcases hx with h | h | h <;> · cases h; simp [zwEdgeEval_e4]
      all_goals rcases hx with h | h <;> · cases h; simp [zwEdgeEval_e4]
  · constructor
    · rintro (h | h) <;> rw [zwEdgeEval_e5] at h
      · obtain ⟨hd, hs, hr⟩ := zwDiagV_inj (Nat.le_of_lt s'.2) (Nat.lt_succ_iff.mp s.2)
          (by omega) r.2 h
        have hsL : s.1 < (zwFlatLits Cs).length := by rw [← hs]; exact s'.2
        rw [(Fin.ext hr.symm : r = ⟨1, by omega⟩)]
        simp only [zwDiagIncidentList, List.mem_cons, List.mem_nil_iff, or_false,
          eq_true hsL, ↓reduceDIte]
        exact Or.inl (congrArg₂ ZWEdgeIdx.e5 (Fin.ext hd) (Fin.ext hs))
      · obtain ⟨hd, hs, hr⟩ := zwDiagV_inj (by have := s'.2; omega) (Nat.lt_succ_iff.mp s.2)
          (by omega) r.2 h
        have hs0 : s.1 ≠ 0 := by omega
        rw [(Fin.ext hr.symm : r = ⟨0, by omega⟩)]
        simp only [zwDiagIncidentList, List.mem_cons, List.mem_nil_iff, or_false,
          eq_false hs0, ↓reduceDIte]
        exact Or.inl (congrArg₂ ZWEdgeIdx.e5 (Fin.ext hd) (Fin.ext (by dsimp only; omega)))
    · intro hx
      rcases r with ⟨r, hr⟩; interval_cases r <;> dsimp only [zwDiagIncidentList] at hx <;>
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      · rcases hx with h0 | h1'
        · by_cases hs0 : s.1 = 0
          · simp only [eq_true hs0, ↓reduceDIte] at h0
            exact absurd h0 (zwDiagStartEdge_ne (by simp) (by simp) (by simp) (by simp))
          · simp only [eq_false hs0, ↓reduceDIte] at h0; right; cases h0; rw [zwEdgeEval_e5]
            rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hs0)]
        · cases h1'
      · rcases hx with h0 | h1'
        · by_cases hsL : s.1 < (zwFlatLits Cs).length
          · simp only [eq_true hsL, ↓reduceDIte] at h0; left; cases h0; rfl
          · simp only [eq_false hsL, ↓reduceDIte] at h0
            exact absurd h0 (zwDiagEndEdge_ne (by simp) (by simp) (by simp) (by simp))
        · cases h1'
      · rcases hx with h | h | h <;> cases h
      · rcases hx with h | h | h <;> cases h
      all_goals rcases hx with h | h <;> cases h
  · have hb := zwEdgeEval_e6_bounds k r'
    rw [mem_zwDiagIncidentList_other hL (by simp) (by simp)]
    constructor
    · rintro (h | h)
      · omega
      · have hk' : k.1 < nonFirst.length := k.2
        rcases r' with ⟨r', hr'⟩; interval_cases r' <;> simp only [zwEdgeEval_e6] at h
        · obtain ⟨hd, hs, hr⟩ :=
            zwDiagV_inj (Nat.zero_le _) (Nat.lt_succ_iff.mp s.2) (by omega) r.2 h
          refine Or.inl ⟨hr.symm, hs.symm, ?_⟩
          rw [zwDiagStartEdge_def]; dsimp only [oneOccs, nonFirst, lits] at *
          simp only [eq_false (by omega : ¬ d.1 < (zwOneOccs (zwFlatLits Cs)).length),
            eq_true (by omega : d.1 < (zwOneOccs (zwFlatLits Cs)).length +
              2 * (zwNonFirstOccs (zwFlatLits Cs)).length), ↓reduceDIte]
          exact congrArg₂ ZWEdgeIdx.e6 (Fin.ext (by dsimp only; omega)) (Fin.ext (by
            dsimp only; simp [show (d.1 - (zwOneOccs (zwFlatLits Cs)).length) % 2 = 0 by omega]))
        · obtain ⟨hd, hs, hr⟩ := zwDiagV_inj le_rfl (Nat.lt_succ_iff.mp s.2) (by omega) r.2 h
          refine Or.inr ⟨hr.symm, hs.symm, ?_⟩
          rw [zwDiagEndEdge_def]; dsimp only [oneOccs, nonFirst, lits] at *
          simp only [eq_false (by omega : ¬ d.1 < (zwOneOccs (zwFlatLits Cs)).length),
            eq_true (by omega : d.1 < (zwOneOccs (zwFlatLits Cs)).length +
              2 * (zwNonFirstOccs (zwFlatLits Cs)).length), ↓reduceDIte]
          exact congrArg₂ ZWEdgeIdx.e6 (Fin.ext (by dsimp only; omega)) (Fin.ext (by
            dsimp only; simp [show (d.1 - (zwOneOccs (zwFlatLits Cs)).length) % 2 = 0 by omega]))
        · obtain ⟨hd, hs, hr⟩ :=
            zwDiagV_inj (Nat.zero_le _) (Nat.lt_succ_iff.mp s.2) (by omega) r.2 h
          refine Or.inl ⟨hr.symm, hs.symm, ?_⟩
          rw [zwDiagStartEdge_def]; dsimp only [oneOccs, nonFirst, lits] at *
          simp only [eq_false (by omega : ¬ d.1 < (zwOneOccs (zwFlatLits Cs)).length),
            eq_true (by omega : d.1 < (zwOneOccs (zwFlatLits Cs)).length +
              2 * (zwNonFirstOccs (zwFlatLits Cs)).length), ↓reduceDIte]
          exact congrArg₂ ZWEdgeIdx.e6 (Fin.ext (by dsimp only; omega)) (Fin.ext (by
            dsimp only
            simp [show ¬((d.1 - (zwOneOccs (zwFlatLits Cs)).length) % 2 = 0) by omega]))
        · obtain ⟨hd, hs, hr⟩ := zwDiagV_inj le_rfl (Nat.lt_succ_iff.mp s.2) (by omega) r.2 h
          refine Or.inr ⟨hr.symm, hs.symm, ?_⟩
          rw [zwDiagEndEdge_def]; dsimp only [oneOccs, nonFirst, lits] at *
          simp only [eq_false (by omega : ¬ d.1 < (zwOneOccs (zwFlatLits Cs)).length),
            eq_true (by omega : d.1 < (zwOneOccs (zwFlatLits Cs)).length +
              2 * (zwNonFirstOccs (zwFlatLits Cs)).length), ↓reduceDIte]
          exact congrArg₂ ZWEdgeIdx.e6 (Fin.ext (by dsimp only; omega)) (Fin.ext (by
            dsimp only
            simp [show ¬((d.1 - (zwOneOccs (zwFlatLits Cs)).length) % 2 = 0) by omega]))
    · rintro (⟨hr0, hs0, h0⟩ | ⟨hr1, hsL, h0⟩) <;> right
      · by_cases hd1 : d.1 < oneOccs.length
        · rw [zwDiagStartEdge_def] at h0; dsimp only [oneOccs, nonFirst, lits] at h0 hd1
          simp only [eq_true hd1, ↓reduceDIte] at h0
          exact absurd h0 (zwPosOrNegEdge_ne (by simp) (by simp))
        · by_cases hd2 : d.1 < oneOccs.length + 2 * nonFirst.length
          · rw [zwDiagStartEdge_def] at h0; dsimp only [oneOccs, nonFirst, lits] at h0 hd1 hd2
            simp only [eq_false hd1, eq_true hd2, ↓reduceDIte] at h0
            split_ifs at h0 with hmod
            · have hk_eq : k.1 = (d.1 - oneOccs.length) / 2 := by cases h0; rfl
              have hr'_eq : r' = ⟨0, by omega⟩ := by cases h0; rfl
              have hdeq : (zwOneOccs (zwFlatLits Cs)).length + 2 * k.1 = d.1 := by
                dsimp only [oneOccs, lits] at hk_eq; omega
              rw [hr'_eq, hs0, hr0]; simp only [zwEdgeEval_e6]; rw [hdeq]
            · have hk_eq : k.1 = (d.1 - oneOccs.length) / 2 := by cases h0; rfl
              have hr'_eq : r' = ⟨2, by omega⟩ := by cases h0; rfl
              have hdeq : (zwOneOccs (zwFlatLits Cs)).length + 2 * k.1 + 1 = d.1 := by
                dsimp only [oneOccs, lits] at hk_eq; omega
              rw [hr'_eq, hs0, hr0]; simp only [zwEdgeEval_e6]; rw [hdeq]
          · rw [zwDiagStartEdge_def] at h0; dsimp only [oneOccs, nonFirst, lits] at h0 hd1 hd2
            simp only [eq_false hd1, eq_false hd2, ↓reduceDIte] at h0; cases h0
      · by_cases hd1 : d.1 < oneOccs.length
        · rw [zwDiagEndEdge_def] at h0; dsimp only [oneOccs, nonFirst, lits] at h0 hd1
          simp only [eq_true hd1, ↓reduceDIte] at h0
          exact absurd h0 (zwZ1PortEdge_ne (by simp) (by simp))
        · by_cases hd2 : d.1 < oneOccs.length + 2 * nonFirst.length
          · rw [zwDiagEndEdge_def] at h0; dsimp only [oneOccs, nonFirst, lits] at h0 hd1 hd2
            simp only [eq_false hd1, eq_true hd2, ↓reduceDIte] at h0
            split_ifs at h0 with hmod
            · have hk_eq : k.1 = (d.1 - oneOccs.length) / 2 := by cases h0; rfl
              have hr'_eq : r' = ⟨1, by omega⟩ := by cases h0; rfl
              have hdeq : (zwOneOccs (zwFlatLits Cs)).length + 2 * k.1 = d.1 := by
                dsimp only [oneOccs, lits] at hk_eq; omega
              rw [hr'_eq, hsL, hr1]; simp only [zwEdgeEval_e6]; rw [hdeq]
            · have hk_eq : k.1 = (d.1 - oneOccs.length) / 2 := by cases h0; rfl
              have hr'_eq : r' = ⟨3, by omega⟩ := by cases h0; rfl
              have hdeq : (zwOneOccs (zwFlatLits Cs)).length + 2 * k.1 + 1 = d.1 := by
                dsimp only [oneOccs, lits] at hk_eq; omega
              rw [hr'_eq, hsL, hr1]; simp only [zwEdgeEval_e6]; rw [hdeq]
          · rw [zwDiagEndEdge_def] at h0; dsimp only [oneOccs, nonFirst, lits] at h0 hd1 hd2
            simp only [eq_false hd1, eq_false hd2, ↓reduceDIte] at h0; cases h0
  · have hb := zwEdgeEval_e7_bounds f r'
    rw [mem_zwDiagIncidentList_other hL (by simp) (by simp)]
    constructor
    · rintro (h | h)
      · omega
      · rcases r' with ⟨r', hr'⟩; interval_cases r' <;> simp only [zwEdgeEval_e7] at h
        · obtain ⟨hd, hs, hr⟩ :=
            zwDiagV_inj (Nat.zero_le _) (Nat.lt_succ_iff.mp s.2) (by omega) r.2 h
          refine Or.inl ⟨hr.symm, hs.symm, ?_⟩
          rw [zwDiagStartEdge_def]; dsimp only [oneOccs, nonFirst, lits] at *
          simp only [eq_false (by omega : ¬ d.1 < (zwOneOccs (zwFlatLits Cs)).length),
            eq_false (by omega : ¬ d.1 < (zwOneOccs (zwFlatLits Cs)).length +
              2 * (zwNonFirstOccs (zwFlatLits Cs)).length), ↓reduceDIte]
          exact congrArg (fun idx ↦ ZWEdgeIdx.e7 idx ⟨0, by omega⟩) (Fin.ext (by dsimp only; omega))
        · obtain ⟨hd, hs, hr⟩ := zwDiagV_inj le_rfl (Nat.lt_succ_iff.mp s.2) (by omega) r.2 h
          refine Or.inr ⟨hr.symm, hs.symm, ?_⟩
          rw [zwDiagEndEdge_def]; dsimp only [oneOccs, nonFirst, lits] at *
          simp only [eq_false (by omega : ¬ d.1 < (zwOneOccs (zwFlatLits Cs)).length),
            eq_false (by omega : ¬ d.1 < (zwOneOccs (zwFlatLits Cs)).length +
              2 * (zwNonFirstOccs (zwFlatLits Cs)).length), ↓reduceDIte]
          exact congrArg (fun idx ↦ ZWEdgeIdx.e7 idx ⟨1, by omega⟩) (Fin.ext (by dsimp only; omega))
    · rintro (⟨hr0, hs0, h0⟩ | ⟨hr1, hsL, h0⟩) <;> right
      · by_cases hd1 : d.1 < oneOccs.length
        · rw [zwDiagStartEdge_def] at h0; dsimp only [oneOccs, nonFirst, lits] at h0 hd1
          simp only [eq_true hd1, ↓reduceDIte] at h0
          exact absurd h0 (zwPosOrNegEdge_ne (by simp) (by simp))
        · by_cases hd2 : d.1 < oneOccs.length + 2 * nonFirst.length
          · rw [zwDiagStartEdge_def] at h0; dsimp only [oneOccs, nonFirst, lits] at h0 hd1 hd2
            simp only [eq_false hd1, eq_true hd2, ↓reduceDIte] at h0; cases h0
          · rw [zwDiagStartEdge_def] at h0; dsimp only [oneOccs, nonFirst, lits] at h0 hd1 hd2
            simp only [eq_false hd1, eq_false hd2, ↓reduceDIte] at h0
            have hf_eq : f.1 = d.1 - (oneOccs.length + 2 * nonFirst.length) := by cases h0; rfl
            have hr_eq : r' = ⟨0, by omega⟩ := by cases h0; rfl
            have hfeq : (zwOneOccs (zwFlatLits Cs)).length +
                2 * (zwNonFirstOccs (zwFlatLits Cs)).length + f.1 = d.1 := by
              dsimp only [oneOccs, nonFirst, lits] at hf_eq hd2; omega
            rw [hr_eq, hs0, hr0]; simp only [zwEdgeEval_e7]; rw [hfeq]
      · by_cases hd1 : d.1 < oneOccs.length
        · rw [zwDiagEndEdge_def] at h0; dsimp only [oneOccs, nonFirst, lits] at h0 hd1
          simp only [eq_true hd1, ↓reduceDIte] at h0
          exact absurd h0 (zwZ1PortEdge_ne (by simp) (by simp))
        · by_cases hd2 : d.1 < oneOccs.length + 2 * nonFirst.length
          · rw [zwDiagEndEdge_def] at h0; dsimp only [oneOccs, nonFirst, lits] at h0 hd1 hd2
            simp only [eq_false hd1, eq_true hd2, ↓reduceDIte] at h0; cases h0
          · rw [zwDiagEndEdge_def] at h0; dsimp only [oneOccs, nonFirst, lits] at h0 hd1 hd2
            simp only [eq_false hd1, eq_false hd2, ↓reduceDIte] at h0
            have hf_eq : f.1 = d.1 - (oneOccs.length + 2 * nonFirst.length) := by cases h0; rfl
            have hr_eq : r' = ⟨1, by omega⟩ := by cases h0; rfl
            have hfeq : (zwOneOccs (zwFlatLits Cs)).length +
                2 * (zwNonFirstOccs (zwFlatLits Cs)).length + f.1 = d.1 := by
              dsimp only [oneOccs, nonFirst, lits] at hf_eq hd2; omega
            rw [hr_eq, hsL, hr1]; simp only [zwEdgeEval_e7]; rw [hfeq]
  · have hb := zwEdgeEval_e8_bounds j r'
    exact ⟨fun h ↦ by rcases h with h | h <;> omega,
      fun h ↦ absurd h (not_mem_zwDiagIncidentList (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp))⟩
  · have hb := zwEdgeEval_e9_bounds j r'
    rw [mem_zwDiagIncidentList_other hL (by simp) (by simp)]
    constructor
    · rintro (h | h)
      · rcases r' with ⟨r', hr'⟩; interval_cases r'
        · simp only [zwEdgeEval_e9] at h
          by_cases hj0 : j.1 = 0
          · simp only [eq_true hj0, ↓reduceIte,
              List.getD_eq_getElem _ 0 (by rw [zwZ1Ports_length]; exact hL)] at h
            obtain ⟨hd1, hsL, hr1, hd0⟩ := (zwZ1Ports_getElem_eq_zwDiagV_iff d s r hL).mp h
            refine Or.inr ⟨hr1, hsL, ?_⟩; rw [eq_comm, zwDiagEndEdge_eq_e9_iff]
            exact ⟨hd1, by have := j.2; omega, Or.inl ⟨hd0.symm, hj0, rfl⟩⟩
          · simp only [eq_false hj0, ↓reduceIte] at h
            have hge : zwBaseMerge Cs ≤ zwMergeV Cs (j.1 - 1) 3 := by rw [zwMergeV_def]; omega
            omega
        · simp only [zwEdgeEval_e9] at h
          have hj1 : j.1 + 1 < (zwFlatLits Cs).length := by have := j.2; omega
          rw [List.getD_eq_getElem _ 0 (by rw [zwZ1Ports_length]; exact hj1)] at h
          obtain ⟨hd1, hsL, hr1, hpd⟩ := (zwZ1Ports_getElem_eq_zwDiagV_iff d s r hj1).mp h
          refine Or.inr ⟨hr1, hsL, ?_⟩; rw [eq_comm, zwDiagEndEdge_eq_e9_iff]
          exact ⟨hd1, by have := j.2; omega, Or.inr ⟨by omega, hpd, rfl⟩⟩
      · omega
    · rintro (⟨_, _, h0⟩ | ⟨hr1, hsL, h0⟩)
      · exact absurd h0 (zwDiagStartEdge_ne (by simp) (by simp) (by simp) (by simp))
      · left; rw [eq_comm, zwDiagEndEdge_eq_e9_iff] at h0
        rcases h0 with ⟨hd1, _, ⟨hd0, hj0, hr'⟩ | ⟨_, hj1, hr'⟩⟩
        · rw [(Fin.ext hr' : r' = ⟨0, by omega⟩)]
          simp only [zwEdgeEval_e9, eq_true hj0, ↓reduceIte,
            List.getD_eq_getElem _ 0 (by rw [zwZ1Ports_length]; exact hL)]
          exact (zwZ1Ports_getElem_eq_zwDiagV_iff d s r hL).mpr ⟨hd1, hsL, hr1, hd0.symm⟩
        · have hlt : j.1 + 1 < (zwFlatLits Cs).length := by have := j.2; omega
          rw [(Fin.ext hr' : r' = ⟨1, by omega⟩)]
          simp only [zwEdgeEval_e9, List.getD_eq_getElem _ 0 (by rw [zwZ1Ports_length]; exact hlt)]
          exact (zwZ1Ports_getElem_eq_zwDiagV_iff d s r hlt).mpr ⟨hd1, hsL, hr1, hj1⟩
  · have hb := zwEdgeEval_e10_bounds hL r'
    rw [mem_zwDiagIncidentList_other hL (by simp) (by simp)]
    have hr2 : r'.1 = 0 ∨ r'.1 = 1 := by have := r'.2; split_ifs at this <;> omega
    constructor
    · rintro (h | h)
      · rcases hr2 with hr0 | hr1
        · by_cases hL1 : (zwFlatLits Cs).length = 1
          · rw [zwE10_eq_zero hr0] at h
            simp only [zwEdgeEval_e10, zwFinalZVert_def] at h; split_ifs at h with hle
            · rw [List.getD_eq_getElem _ 0 (by rw [zwZ1Ports_length]; exact hL)] at h
              obtain ⟨hd1, hsL, hr1', _⟩ := (zwZ1Ports_getElem_eq_zwDiagV_iff d s r hL).mp h
              refine Or.inr ⟨hr1', hsL, ?_⟩; rw [eq_comm, zwDiagEndEdge_eq_e10_iff]
              exact ⟨hd1, hL1, hr0⟩
            · exact absurd (by omega) hle
          · have hge := hb.2.1 (by omega) hr0; omega
        · rw [zwE10_eq_one hr1] at h; simp only [zwEdgeEval_e10] at h; omega
      · omega
    · rintro (⟨_, _, h0⟩ | ⟨hr1, hsL, h0⟩)
      · exact absurd h0 (zwDiagStartEdge_ne (by simp) (by simp) (by simp) (by simp))
      · left; rw [eq_comm, zwDiagEndEdge_eq_e10_iff] at h0
        rcases h0 with ⟨hd1, hL1, hr0⟩
        have hd0 : d.1 = 0 := by
          have := (zw_nOne_add_nMulti_add_c_eq (zwFlatLits Cs)).2
          omega
        rw [zwE10_eq_zero hr0]
        simp only [zwEdgeEval_e10, zwFinalZVert_def]; split_ifs with hle
        · rw [List.getD_eq_getElem _ 0 (by rw [zwZ1Ports_length]; exact hL)]
          exact (zwZ1Ports_getElem_eq_zwDiagV_iff d s r hL).mpr ⟨hd1, hsL, hr1, hd0.symm⟩
        · exact absurd (by omega) hle

/-! ### 5. `Z_1`-Merge Vertices (`incZWEdges_merge`) -/

private lemma zwMergeV_inj {Cs : CNF ℕ} {j₁ r₁ j₂ r₂ : ℕ} (hr₁ : r₁ < 4) (hr₂ : r₂ < 4)
    (h : zwMergeV Cs j₁ r₁ = zwMergeV Cs j₂ r₂) : j₁ = j₂ ∧ r₁ = r₂ := by
  rw [zwMergeV_def, zwMergeV_def] at h; omega

/-- Canonical incident-edge list for vertex `(j, r)` of the `Z_1`-merge chain. -/
@[expose]
def zwMergeIncidentList (Cs : CNF ℕ) (j : Fin ((zwFlatLits Cs).length - 1))
    (r : Fin 4) : List (ZWEdgeIdx Cs) :=
  match r.1 with
  | 0 => [.e9 j ⟨0, by omega⟩, .e8 j ⟨0, by omega⟩, .e8 j ⟨1, by omega⟩]
  | 1 => [.e9 j ⟨1, by omega⟩, .e8 j ⟨3, by omega⟩]
  | 2 => [.e8 j ⟨0, by omega⟩, .e8 j ⟨2, by omega⟩, .e8 j ⟨3, by omega⟩]
  | _ => [.e8 j ⟨1, by omega⟩, .e8 j ⟨2, by omega⟩, zwMergeOutEdge Cs j]

lemma zwMergeIncidentList_def (Cs : CNF ℕ) (j : Fin ((zwFlatLits Cs).length - 1))
    (r : Fin 4) :
    zwMergeIncidentList Cs j r =
      match r.1 with
      | 0 => [.e9 j ⟨0, by omega⟩, .e8 j ⟨0, by omega⟩, .e8 j ⟨1, by omega⟩]
      | 1 => [.e9 j ⟨1, by omega⟩, .e8 j ⟨3, by omega⟩]
      | 2 => [.e8 j ⟨0, by omega⟩, .e8 j ⟨2, by omega⟩, .e8 j ⟨3, by omega⟩]
      | _ => [.e8 j ⟨1, by omega⟩, .e8 j ⟨2, by omega⟩, zwMergeOutEdge Cs j] := rfl

private lemma zwMergeIncidentList_nodup (Cs : CNF ℕ) (j : Fin ((zwFlatLits Cs).length - 1))
    (r : Fin 4) : (zwMergeIncidentList Cs j r).Nodup := by
  rcases r with ⟨r, hr⟩; interval_cases r <;> dsimp only [zwMergeIncidentList]
  · simp [List.nodup_cons]
  · simp [List.nodup_cons]
  · simp [List.nodup_cons]
  · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩
    · simp only [List.mem_cons, not_or]; refine ⟨by simp, ?_⟩
      rw [zwMergeOutEdge_def]; split_ifs <;> simp
    · simp only [List.mem_singleton]; rw [zwMergeOutEdge_def]; split_ifs <;> simp

private lemma not_mem_zwMergeIncidentList {Cs : CNF ℕ} {j : Fin ((zwFlatLits Cs).length - 1)}
    {r : Fin 4} {x : ZWEdgeIdx Cs} (h8 : ∀ j' r', x ≠ .e8 j' r') (h9 : ∀ j' r', x ≠ .e9 j' r')
    (h10 : ∀ r', x ≠ .e10 r') : x ∉ zwMergeIncidentList Cs j r := by
  rcases r with ⟨r, hr⟩; interval_cases r <;> dsimp only [zwMergeIncidentList]
  · simp [h8, h9]
  · simp [h8, h9]
  · simp [h8]
  · rw [zwMergeOutEdge_def]; split_ifs <;> simp [h8, h9, h10]

/-- `Z_1`-merge vertex incidence characterization. -/
theorem incZWEdges_merge {Cs : CNF ℕ} (hCs : Cs ≠ []) (hne : ∀ cl ∈ Cs, cl ≠ [])
    (j : Fin ((zwFlatLits Cs).length - 1)) (r : Fin 4) :
    (incEdgeIdxs (zwCoreEdges Cs) (zwMergeV Cs j.1 r.1)).Perm
      ((zwMergeIncidentList Cs j r).map (zwEdgeFinEquiv Cs).symm) := by
  have hL := zwFlatLits_pos_of_ne_nil hCs hne
  have hm := zwBase_mono Cs
  have hu_ge : zwBaseMerge Cs ≤ zwMergeV Cs j.1 r.1 := by rw [zwMergeV_def]; omega
  have hu_lt : zwMergeV Cs j.1 r.1 < zwVpre Cs := zwMergeV_lt_zwVpre Cs j.2 r.2
  refine incZWEdges_of_nodup_iff (zwMergeIncidentList_nodup Cs j r) ?_
  intro x
  cases x with
  | e8 j' r' =>
    constructor
    · intro h
      have hj : j' = j := by
        rcases r' with ⟨r', hr'⟩; interval_cases r' <;> simp only [zwEdgeEval_e8] at h <;>
          rcases h with h | h <;> exact Fin.ext (zwMergeV_inj (by omega) r.2 h).1
      subst hj; rcases r' with ⟨r', hr'⟩; interval_cases r' <;> simp only [zwEdgeEval_e8] at h <;>
        rcases h with h | h <;>
        · rw [(Fin.ext (zwMergeV_inj (by omega) r.2 h).2.symm : r = ⟨_, by omega⟩)]
          simp [zwMergeIncidentList]
    · intro hx
      rcases r with ⟨r, hr⟩; interval_cases r <;> dsimp only [zwMergeIncidentList] at hx <;>
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      · rcases hx with h | h | h
        · cases h
        · cases h; simp [zwEdgeEval_e8]
        · cases h; simp [zwEdgeEval_e8]
      · rcases hx with h | h
        · cases h
        · cases h; simp [zwEdgeEval_e8]
      · rcases hx with h | h | h <;> · cases h; simp [zwEdgeEval_e8]
      · rcases hx with h | h | h
        · cases h; simp [zwEdgeEval_e8]
        · cases h; simp [zwEdgeEval_e8]
        · rw [zwMergeOutEdge_def] at h; split_ifs at h
  | e9 j' r' =>
    constructor
    · rintro (h | h)
      · rcases r' with ⟨r', hr'⟩; interval_cases r'
        · simp only [zwEdgeEval_e9] at h
          by_cases hj0 : j'.1 = 0
          · simp only [eq_true hj0, ↓reduceIte] at h
            have hlen : 0 < (zwZ1Ports Cs).length := by rw [zwZ1Ports_length]; exact hL
            have h0 := (zwZ1Ports_bounds Cs
              (List.getD_eq_getElem _ 0 hlen ▸ List.getElem_mem hlen)).2; omega
          · simp only [eq_false hj0, ↓reduceIte] at h
            obtain ⟨_, hr_eq⟩ := zwMergeV_inj (by omega) r.2 h
            rw [(Fin.ext hr_eq.symm : r = ⟨3, by omega⟩)]
            simp only [zwMergeIncidentList, List.mem_cons, List.mem_nil_iff, or_false,
              zwMergeOutEdge_def]
            right; right; split_ifs with hj1
            · exact congrArg (fun jx ↦ ZWEdgeIdx.e9 jx ⟨0, by omega⟩) (Fin.ext (by dsimp; omega))
            · exact absurd (by omega) hj1
        · simp only [zwEdgeEval_e9] at h
          have hlen : j'.1 + 1 < (zwZ1Ports Cs).length := by
            rw [zwZ1Ports_length]; have := j'.2; omega
          have h1 := (zwZ1Ports_bounds Cs
            (List.getD_eq_getElem _ 0 hlen ▸ List.getElem_mem hlen)).2; omega
      · rcases r' with ⟨r', hr'⟩; interval_cases r' <;> simp only [zwEdgeEval_e9] at h <;>
          · obtain ⟨hj_eq, hr_eq⟩ := zwMergeV_inj (by omega) r.2 h
            rw [Fin.ext hj_eq, (Fin.ext hr_eq.symm : r = ⟨_, by omega⟩)]
            simp [zwMergeIncidentList]
    · intro hx
      rcases r with ⟨r, hr⟩; interval_cases r <;> dsimp only [zwMergeIncidentList] at hx <;>
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      · rcases hx with h | h | h
        · cases h; right; simp [zwEdgeEval_e9]
        · cases h
        · cases h
      · rcases hx with h | h
        · cases h; right; simp [zwEdgeEval_e9]
        · cases h
      · rcases hx with h | h | h <;> cases h
      · rcases hx with h | h | h
        · cases h
        · cases h
        · by_cases hj1 : j.1 + 1 < (zwFlatLits Cs).length - 1
          · rw [zwMergeOutEdge_def] at h; simp only [eq_true hj1, ↓reduceDIte] at h
            have hj' : j'.1 = j.1 + 1 := by cases h; rfl
            have hr' : r' = ⟨0, by omega⟩ := by cases h; rfl
            rw [hr']; left; simp only [zwEdgeEval_e9, eq_false (by omega : ¬ j'.1 = 0), ↓reduceIte]
            congr 1; omega
          · rw [zwMergeOutEdge_def] at h; simp only [eq_false hj1, ↓reduceDIte] at h; cases h
  | e10 r' =>
    have hb := zwEdgeEval_e10_bounds hL r'
    have hr2 : r'.1 = 0 ∨ r'.1 = 1 := by have := r'.2; split_ifs at this <;> omega
    have hL2 : (zwFlatLits Cs).length ≠ 1 := by have := j.2; omega
    constructor
    · rintro (h | h)
      · rcases hr2 with hr0 | hr1
        · have hr'_eq : r' = ⟨0, by omega⟩ := zwE10_eq_zero hr0
          rw [hr'_eq] at h
          simp only [zwEdgeEval_e10, zwFinalZVert_def] at h; split_ifs at h with hle
          · exact absurd hle (by have := j.2; omega)
          · obtain ⟨_, hr_eq⟩ := zwMergeV_inj (by omega) r.2 h
            rw [(Fin.ext hr_eq.symm : r = ⟨3, by omega⟩)]
            simp only [zwMergeIncidentList, List.mem_cons, List.mem_nil_iff, or_false,
              zwMergeOutEdge_def]
            have hj1 : ¬ j.1 + 1 < (zwFlatLits Cs).length - 1 := by have := j.2; omega
            right; right
            conv_rhs => simp only [eq_false hj1, ↓reduceDIte]
            exact congrArg ZWEdgeIdx.e10 (Fin.ext hr0)
        · rw [zwE10_eq_one hr1] at h; simp only [zwEdgeEval_e10] at h; omega
      · omega
    · intro hx; left
      rcases r with ⟨r, hr⟩; interval_cases r <;> dsimp only [zwMergeIncidentList] at hx <;>
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      · rcases hx with h | h | h <;> cases h
      · rcases hx with h | h <;> cases h
      · rcases hx with h | h | h <;> cases h
      · rcases hx with h | h | h
        · cases h
        · cases h
        · by_cases hj1 : j.1 + 1 < (zwFlatLits Cs).length - 1
          · rw [zwMergeOutEdge_def] at h; simp only [eq_true hj1, ↓reduceDIte] at h; cases h
          · rw [zwMergeOutEdge_def] at h; simp only [eq_false hj1, ↓reduceDIte] at h
            cases h; simp only [zwEdgeEval_e10, zwFinalZVert_def]; split_ifs with hle
            · exact absurd hle (by have := j.2; omega)
            · congr 1; have := j.2; omega
  | e1 a =>
    have hb := zwEdgeEval_e1_bounds a
    exact ⟨fun h ↦ by rcases h with h | h <;> omega,
      fun h ↦ absurd h (not_mem_zwMergeIncidentList (by simp) (by simp) (by simp))⟩
  | e2 a =>
    have hb := zwEdgeEval_e2_bounds a
    exact ⟨fun h ↦ by rcases h with h | h <;> omega,
      fun h ↦ absurd h (not_mem_zwMergeIncidentList (by simp) (by simp) (by simp))⟩
  | e3 a b =>
    have hb := zwEdgeEval_e3_bounds a b
    exact ⟨fun h ↦ by rcases h with h | h <;> omega,
      fun h ↦ absurd h (not_mem_zwMergeIncidentList (by simp) (by simp) (by simp))⟩
  | e4 a b c =>
    have hb := zwEdgeEval_e4_bounds a b c
    exact ⟨fun h ↦ by rcases h with h | h <;> omega,
      fun h ↦ absurd h (not_mem_zwMergeIncidentList (by simp) (by simp) (by simp))⟩
  | e5 a b =>
    have hb := zwEdgeEval_e5_bounds a b
    exact ⟨fun h ↦ by rcases h with h | h <;> omega,
      fun h ↦ absurd h (not_mem_zwMergeIncidentList (by simp) (by simp) (by simp))⟩
  | e6 a b =>
    have hb := zwEdgeEval_e6_bounds a b
    exact ⟨fun h ↦ by rcases h with h | h <;> omega,
      fun h ↦ absurd h (not_mem_zwMergeIncidentList (by simp) (by simp) (by simp))⟩
  | e7 a b =>
    have hb := zwEdgeEval_e7_bounds a b
    exact ⟨fun h ↦ by rcases h with h | h <;> omega,
      fun h ↦ absurd h (not_mem_zwMergeIncidentList (by simp) (by simp) (by simp))⟩

/-! ### 6. Closing Vertices `zwVpre` and `zwVpre + 1` -/

/-- Canonical incident-edge list at closing vertex `zwVpre Cs`. -/
@[expose]
def zwVpreIncidentList (Cs : CNF ℕ) : List (ZWEdgeIdx Cs) :=
  if h : zwVpre Cs % 2 == 0 then
    [.e10 ⟨0, by simp [h]⟩, .e10 ⟨1, by simp [h]⟩]
  else
    [.e10 ⟨0, by simp [h]⟩]

lemma zwVpreIncidentList_def (Cs : CNF ℕ) :
    zwVpreIncidentList Cs =
      if h : zwVpre Cs % 2 == 0 then
        [.e10 ⟨0, by simp [h]⟩, .e10 ⟨1, by simp [h]⟩]
      else
        [.e10 ⟨0, by simp [h]⟩] := rfl

private lemma zwVpreIncidentList_nodup (Cs : CNF ℕ) : (zwVpreIncidentList Cs).Nodup := by
  dsimp only [zwVpreIncidentList]; split_ifs
  · exact List.nodup_cons.mpr ⟨by simp, List.nodup_singleton _⟩
  · exact List.nodup_singleton _

private lemma zwVpreIncident_ne {Cs : CNF ℕ} {x : ZWEdgeIdx Cs} (h10 : ∀ r, x ≠ .e10 r) :
    x ∉ zwVpreIncidentList Cs := by
  dsimp only [zwVpreIncidentList]; split_ifs <;> simp [h10]

private lemma zwEdgeEval_lt_zwVpre_of_ne_e10 {Cs : CNF ℕ} {x : ZWEdgeIdx Cs}
    (h10 : ∀ r, x ≠ .e10 r) :
    (zwEdgeEval Cs x).1 < zwVpre Cs ∧ (zwEdgeEval Cs x).2 < zwVpre Cs := by
  have hm := zwBase_mono Cs
  rcases x with e | idx | ⟨k, r⟩ | ⟨d, s, r⟩ | ⟨d, s⟩ | ⟨k, r⟩ | ⟨f, r⟩ | ⟨j, r⟩ | ⟨j, r⟩ | r
  case e10 => exact absurd rfl (h10 r)
  all_goals first
    | (have := zwEdgeEval_e1_bounds e; omega)
    | (have := zwEdgeEval_e2_bounds idx; omega)
    | (have := zwEdgeEval_e3_bounds k r; omega)
    | (have := zwEdgeEval_e4_bounds d s r; omega)
    | (have := zwEdgeEval_e5_bounds d s; omega)
    | (have := zwEdgeEval_e6_bounds k r; omega)
    | (have := zwEdgeEval_e7_bounds f r; omega)
    | (have := zwEdgeEval_e8_bounds j r; omega)
    | (have := zwEdgeEval_e9_bounds j r; omega)

/-- Closing vertex `zwVpre Cs` incidence characterization. -/
theorem incZWEdges_vpre {Cs : CNF ℕ} (hCs : Cs ≠ []) (hne : ∀ cl ∈ Cs, cl ≠ []) :
    (incEdgeIdxs (zwCoreEdges Cs) (zwVpre Cs)).Perm
      ((zwVpreIncidentList Cs).map (zwEdgeFinEquiv Cs).symm) := by
  have hL := zwFlatLits_pos_of_ne_nil hCs hne
  have hm := zwBase_mono Cs
  have hfin := zwFinalZVert_lt_zwVpre hL
  refine incZWEdges_of_nodup_iff (zwVpreIncidentList_nodup Cs) ?_
  intro x
  by_cases h10 : ∃ r', x = .e10 r'
  · obtain ⟨r', rfl⟩ := h10
    have hr2 : r'.1 = 0 ∨ r'.1 = 1 := by have := r'.2; split_ifs at this <;> omega
    constructor
    · intro _; dsimp only [zwVpreIncidentList]
      rcases hr2 with hr0 | hr1
      · split_ifs with hmod
        · simp [zwE10_eq_zero hr0]
        · exact List.mem_singleton.mpr (congrArg ZWEdgeIdx.e10 (zwE10_eq_zero hr0))
      · have hmod : (zwVpre Cs % 2 == 0) = true := by
          have := r'.2; split_ifs at this with h <;> [exact h; omega]
        simp [eq_true hmod, ↓reduceDIte, zwE10_eq_one hr1]
    · intro hx; dsimp only [zwVpreIncidentList] at hx
      split_ifs at hx with hmod <;>
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      · rcases hx with h0 | h1
        · rw [h0]; right; rfl
        · rw [h1]; left; rfl
      · rw [hx]; right; rfl
  · push Not at h10
    have hb := zwEdgeEval_lt_zwVpre_of_ne_e10 h10
    exact ⟨fun h ↦ by omega, fun h ↦ absurd h (zwVpreIncident_ne h10)⟩

/-- Auxiliary parity-closing vertex `zwVpre Cs + 1` incidence characterization (when `zwVpre Cs`
is even). -/
theorem incZWEdges_vpre_succ {Cs : CNF ℕ} (hCs : Cs ≠ []) (hne : ∀ cl ∈ Cs, cl ≠ [])
    (hmod : (zwVpre Cs % 2 == 0) = true) :
    (incEdgeIdxs (zwCoreEdges Cs) (zwVpre Cs + 1)).Perm
      ([ZWEdgeIdx.e10 ⟨1, by simp [hmod]⟩].map (zwEdgeFinEquiv Cs).symm) := by
  have hL := zwFlatLits_pos_of_ne_nil hCs hne
  have hm := zwBase_mono Cs
  have hfin := zwFinalZVert_lt_zwVpre hL
  refine incZWEdges_of_nodup_iff (List.nodup_singleton _) ?_
  intro x
  by_cases h10 : ∃ r', x = .e10 r'
  · obtain ⟨r', rfl⟩ := h10
    have hr2 : r'.1 = 0 ∨ r'.1 = 1 := by
      have := r'.2; simp only [hmod, ↓reduceIte] at this; omega
    simp only [List.mem_singleton]
    constructor
    · intro h
      rcases hr2 with hr0 | hr1
      · rw [zwE10_eq_zero hr0] at h; simp only [zwEdgeEval_e10] at h; omega
      · exact congrArg ZWEdgeIdx.e10 (zwE10_eq_one hr1)
    · intro h; rw [h]; right; rfl
  · push Not at h10
    have hb := zwEdgeEval_lt_zwVpre_of_ne_e10 h10
    simp only [List.mem_singleton]
    exact ⟨fun h ↦ by omega, fun h ↦ absurd h (h10 _)⟩

end Papers.arxiv_2304_02524

end
