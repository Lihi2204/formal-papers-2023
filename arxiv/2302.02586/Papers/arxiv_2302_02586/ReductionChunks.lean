module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideo Bannai, Mitsuru Funakoshi, Kazuhiro
   Kurita, Yuto Nakashima, Kazuhisa Seto, Takeaki Uno, "Optimal LZ-End Parsing is Hard",
   arXiv:2302.02586, https://arxiv.org/abs/2302.02586. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02586.ReductionDefs
import Mathlib.Data.List.GetD

/-!
# Chunk-Splitting and `R_i`-Block Substring Lemmas

This module provides the structural machinery used to prove the lower bound
`z_end(W_G) ≥ 13n + 22m + τ_G` in `ReductionLower`:

* Unique-hash chunk decomposition of any LZ-End parsing (`split_at_chunks`),
* Phrase-infix and singleton-suffix tracing across chunk boundaries
  (`infix_of_seg_phrase_gt_one`, `suffix_of_seg_singleton_gt_one`),
* Small-chunk lower bounds (`seg_len_ge_two_of_not_infix`, `seg_len_ge_three_of_no_pair`),
* Exact character formulas and length-4 uniqueness inside `blockRBody`
  (`blockRBody_edge_pos`, `blockRBody_len4_pos_unique`, `blockRBody_vfree_len4`,
  `blockRBody_dollar_e3_pos`), and
* The mod-3 invariant `seg_R_mod3_bound` governing `R_i` segments.

## Main results

* `Papers.arxiv_2302_02586.split_at_chunks`: splits any LZ-End parsing of a unique-hash chunk
  sequence into per-chunk phrase lists.
* `Papers.arxiv_2302_02586.infix_of_seg_phrase_gt_one`: every phrase of length `≥ 2` in a chunk
  occurs as an infix of an earlier chunk body or earlier prefix of the same chunk.
* `Papers.arxiv_2302_02586.suffix_of_seg_singleton_gt_one`: if a chunk is parsed as a single
  phrase of length `≥ 2`, it ends at some phrase boundary of a strictly earlier chunk.
* `Papers.arxiv_2302_02586.blockRBody_len4_pos_unique`: no length-4 substring repeats inside
  `blockRBody edges i`.
* `Papers.arxiv_2302_02586.seg_R_mod3_bound`: mod-3 lower bound for `R_i` segments.
-/

public section

namespace Papers.arxiv_2302_02586

/-! ### Generic Chunk-Splitting Machinery -/

private theorem not_mem_of_mod_ne {l : List ℕ} {h : ℕ} (hh : h % 4 = 3)
    (hl : ∀ x ∈ l, x % 4 ≠ 3) : h ∉ l := fun hm => hl h hm hh

private theorem not_mem_flatMap_chunks_of_ne {cs : List (List ℕ × ℕ)} {h : ℕ} (hh : h % 4 = 3)
    (hmod : ∀ c ∈ cs, c.2 % 4 = 3 ∧ ∀ x ∈ c.1, x % 4 ≠ 3) (hne : ∀ c ∈ cs, c.2 ≠ h) :
    h ∉ cs.flatMap fun c => c.1 ++ [c.2] := by
  intro hm
  rw [List.mem_flatMap] at hm
  obtain ⟨c, hc, h_in⟩ := hm
  rw [List.mem_append, List.mem_singleton] at h_in
  rcases h_in with hb | rfl
  · exact (hmod c hc).2 h hb hh
  · exact hne c hc rfl

private theorem split_at_chunks_aux :
    ∀ (cs : List (List ℕ × ℕ)) (pre : List ℕ) (qs₀ qs_rest : List (List ℕ)),
      IsLZEndParsing (pre ++ cs.flatMap fun c => c.1 ++ [c.2]) (qs₀ ++ qs_rest) →
      qs₀.flatten = pre →
      (∀ c ∈ cs, c.2 ∉ pre) →
      (∀ c ∈ cs, c.2 % 4 = 3 ∧ ∀ x ∈ c.1, x % 4 ≠ 3) →
      (cs.map Prod.snd).Nodup →
      ∃ (segs : List (List (List ℕ))) (hlen : segs.length = cs.length),
        qs_rest = (segs.zip cs).flatMap (fun p => p.1 ++ [[p.2.2]]) ∧
        (∀ r (hr : r < cs.length), (segs[r]'(hlen ▸ hr)).flatten = (cs[r]'hr).1) ∧
        (∀ r (hr : r < cs.length), ∀ q ∈ segs[r]'(hlen ▸ hr), q ≠ []) := by
  intro cs
  induction cs with
  | nil =>
    intro pre qs₀ qs_rest hqs hpre _ _ _
    have hflat : qs₀.flatten ++ qs_rest.flatten = pre := by
      simpa using hqs.1
    rw [hpre] at hflat
    have hrest_nil : qs_rest.flatten = [] :=
      List.append_cancel_left (hflat.trans (List.append_nil pre).symm)
    have hq_nil : qs_rest = [] := by
      cases hq : qs_rest with
      | nil => rfl
      | cons q tail =>
        exfalso
        rw [hq, List.flatten_cons, List.append_eq_nil_iff] at hrest_nil
        exact hqs.2.1 q (by rw [hq]; exact List.mem_append_right _ (List.mem_cons_self ..))
          hrest_nil.1
    exact ⟨[], rfl, by simp [hq_nil], fun r hr => by simp at hr, fun r hr => by simp at hr⟩
  | cons c rest ih =>
    intro pre qs₀ qs_rest hqs hpre hnotpre hmod hnd
    have hc_mod := hmod c (List.mem_cons_self ..)
    have hrest_mod : ∀ c' ∈ rest, c'.2 % 4 = 3 ∧ ∀ x ∈ c'.1, x % 4 ≠ 3 :=
      fun c' hc' => hmod c' (List.mem_cons_of_mem _ hc')
    rw [List.map_cons, List.nodup_cons] at hnd
    have hc_notin_pre : c.2 ∉ pre ++ c.1 := by
      rw [List.mem_append]
      rintro (h1 | h2)
      · exact hnotpre c (List.mem_cons_self ..) h1
      · exact hc_mod.2 c.2 h2 hc_mod.1
    have hc_notin_rest : c.2 ∉ rest.flatMap fun c' => c'.1 ++ [c'.2] :=
      not_mem_flatMap_chunks_of_ne hc_mod.1 hrest_mod
        (fun c' hc' heq => hnd.1 (heq ▸ List.mem_map_of_mem hc'))
    have hqs' : IsLZEndParsing ((pre ++ c.1) ++ [c.2] ++ rest.flatMap fun c' => c'.1 ++ [c'.2])
        (qs₀ ++ qs_rest) := by
      simpa [List.flatMap_cons, List.append_assoc] using hqs
    obtain ⟨qs₁, qs₂, hsplit, hflat₁, hflat₂, _⟩ :=
      IsLZEndParsing.split_at_unique hqs' hc_notin_pre hc_notin_rest
    have hle_len : qs₀.length ≤ qs₁.length := by
      by_contra hgt
      push Not at hgt
      have h1 := congrArg (List.take (qs₁.length + 1)) hsplit
      rw [List.take_append_of_le_length (by omega)] at h1
      have h2 : (qs₁ ++ [c.2] :: qs₂).take (qs₁.length + 1) = qs₁ ++ [[c.2]] := by
        rw [show qs₁ ++ [c.2] :: qs₂ = (qs₁ ++ [[c.2]]) ++ qs₂ by simp [List.append_assoc],
          List.take_left' (by simp)]
      rw [h2] at h1
      have hmem_qs₀ : [c.2] ∈ qs₀ := by
        have hmem_take : [c.2] ∈ qs₀.take (qs₁.length + 1) := by rw [h1]; simp
        exact List.mem_of_mem_take hmem_take
      have hmem_pre : c.2 ∈ pre := by
        rw [← hpre, List.mem_flatten]
        exact ⟨[c.2], hmem_qs₀, List.mem_singleton_self _⟩
      exact hnotpre c (List.mem_cons_self ..) hmem_pre
    have hqs₁_eq : qs₁ = qs₀ ++ qs_rest.take (qs₁.length - qs₀.length) := by
      have h := congrArg (List.take qs₁.length) hsplit
      rw [List.take_left, List.take_append, List.take_of_length_le hle_len] at h
      exact h.symm
    set seg₀ := qs_rest.take (qs₁.length - qs₀.length)
    have hqs_rest_eq : qs_rest = seg₀ ++ [c.2] :: qs₂ := by
      have h := hsplit
      rw [hqs₁_eq, List.append_assoc] at h
      exact List.append_cancel_left h
    have hseg₀_flat : seg₀.flatten = c.1 := by
      rw [hqs₁_eq, List.flatten_append, hpre] at hflat₁
      exact List.append_cancel_left hflat₁
    have hseg₀_ne : ∀ q ∈ seg₀, q ≠ [] := fun q hq =>
      hqs.2.1 q (List.mem_append_right _ (by rw [hqs_rest_eq]; exact List.mem_append_left _ hq))
    have hqs_next : IsLZEndParsing
        ((pre ++ c.1 ++ [c.2]) ++ rest.flatMap fun c' => c'.1 ++ [c'.2])
        ((qs₁ ++ [[c.2]]) ++ qs₂) := by
      have h1 : qs₀ ++ qs_rest = (qs₁ ++ [[c.2]]) ++ qs₂ := by
        simpa [List.append_assoc] using hsplit
      simpa [h1, List.append_assoc] using hqs'
    have hnotpre_next : ∀ c' ∈ rest, c'.2 ∉ pre ++ c.1 ++ [c.2] := by
      intro c' hc' hm
      rw [List.mem_append, List.mem_append, List.mem_singleton] at hm
      rcases hm with (h1 | h2) | h3
      · exact hnotpre c' (List.mem_cons_of_mem _ hc') h1
      · exact hc_mod.2 c'.2 h2 (hrest_mod c' hc').1
      · exact hnd.1 (h3 ▸ List.mem_map_of_mem hc')
    obtain ⟨segs_rest, hlen_rest, hqs₂_eq, hflat_rest, hne_rest⟩ :=
      ih (pre ++ c.1 ++ [c.2]) (qs₁ ++ [[c.2]]) qs₂ hqs_next (by simp [hflat₁])
        hnotpre_next hrest_mod hnd.2
    refine ⟨seg₀ :: segs_rest, by simp [hlen_rest], ?_, ?_, ?_⟩
    · simp only [List.zip_cons_cons, List.flatMap_cons, ← hqs₂_eq, hqs_rest_eq, List.append_assoc]
      rfl
    · intro r hr
      cases r with
      | zero => exact hseg₀_flat
      | succ r => exact hflat_rest r (Nat.lt_of_succ_lt_succ hr)
    · intro r hr
      cases r with
      | zero => exact hseg₀_ne
      | succ r => exact hne_rest r (Nat.lt_of_succ_lt_succ hr)

/-- Any LZ-End parsing of a `#`-terminated chunk sequence with unique hashes splits cleanly into
per-chunk body phrase lists `segs[r]` followed by the singleton `[cs[r].2]`. -/
theorem split_at_chunks {cs : List (List ℕ × ℕ)} {qs : List (List ℕ)}
    (hqs : IsLZEndParsing (cs.flatMap fun c => c.1 ++ [c.2]) qs)
    (hmod : ∀ c ∈ cs, c.2 % 4 = 3 ∧ ∀ x ∈ c.1, x % 4 ≠ 3)
    (hnd : (cs.map Prod.snd).Nodup) :
    ∃ (segs : List (List (List ℕ))) (hlen : segs.length = cs.length),
      qs = (segs.zip cs).flatMap (fun p => p.1 ++ [[p.2.2]]) ∧
      (∀ r (hr : r < cs.length), (segs[r]'(hlen ▸ hr)).flatten = (cs[r]'hr).1) ∧
      (∀ r (hr : r < cs.length), ∀ q ∈ segs[r]'(hlen ▸ hr), q ≠ []) :=
  split_at_chunks_aux cs [] [] qs (by simpa using hqs) rfl (fun _ _ => List.not_mem_nil) hmod hnd

/-- Total number of phrases in a chunk-decomposed parsing equals `∑ (segs[r].length + 1)`. -/
theorem length_zip_flatMap_chunks {segs : List (List (List ℕ))} {cs : List (List ℕ × ℕ)}
    (hlen : segs.length = cs.length) :
    ((segs.zip cs).flatMap (fun p => p.1 ++ [[p.2.2]])).length =
      (segs.map fun s => s.length + 1).sum := by
  induction segs generalizing cs with
  | nil => cases cs <;> simp at hlen ⊢
  | cons s rest ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs_rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.flatMap_cons, List.length_append, List.length_singleton,
        List.map_cons, List.sum_cons, ih hlen]

private theorem zip_take_flatMap_chunks {segs : List (List (List ℕ))} {cs : List (List ℕ × ℕ)}
    (hlen : segs.length = cs.length)
    (hflat : ∀ r (hr : r < cs.length), (segs[r]'(hlen ▸ hr)).flatten = (cs[r]'hr).1)
    {r : ℕ} (hr : r ≤ cs.length) :
    let qs := (segs.zip cs).flatMap (fun p => p.1 ++ [[p.2.2]])
    let idx := ((segs.take r).map fun s => s.length + 1).sum
    qs.take idx = ((segs.take r).zip (cs.take r)).flatMap (fun p => p.1 ++ [[p.2.2]]) ∧
    (qs.take idx).flatten = (cs.take r).flatMap (fun c => c.1 ++ [c.2]) := by
  have h1 : (segs.zip cs).flatMap (fun p => p.1 ++ [[p.2.2]]) =
      ((segs.take r).zip (cs.take r)).flatMap (fun p => p.1 ++ [[p.2.2]]) ++
      ((segs.drop r).zip (cs.drop r)).flatMap (fun p => p.1 ++ [[p.2.2]]) := by
    have hz : segs.zip cs = (segs.take r).zip (cs.take r) ++ (segs.drop r).zip (cs.drop r) := by
      have hlen_t : (segs.take r).length = (cs.take r).length := by simp [hlen]
      rw [← List.zip_append hlen_t, List.take_append_drop, List.take_append_drop]
    rw [hz, List.flatMap_append]
  have hlen_pre : (((segs.take r).zip (cs.take r)).flatMap (fun p => p.1 ++ [[p.2.2]])).length =
      ((segs.take r).map fun s => s.length + 1).sum :=
    length_zip_flatMap_chunks (by simp [hlen])
  have htake : ((segs.zip cs).flatMap (fun p => p.1 ++ [[p.2.2]])).take
      ((segs.take r).map fun s => s.length + 1).sum =
      ((segs.take r).zip (cs.take r)).flatMap (fun p => p.1 ++ [[p.2.2]]) := by
    rw [h1, ← hlen_pre, List.take_left]
  refine ⟨htake, ?_⟩
  rw [htake]
  clear h1 hlen_pre htake
  induction r with
  | zero => simp
  | succ r ih =>
    have hr' : r < cs.length := by omega
    have hr_seg : r < segs.length := hlen ▸ hr'
    rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hr_seg,
      List.getElem?_eq_getElem hr', Option.toList_some, Option.toList_some]
    have hlen_t : (segs.take r).length = (cs.take r).length := by simp [hlen]
    rw [List.zip_append hlen_t, List.flatMap_append, List.flatten_append, ih (by omega),
      List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.flatten_append, List.flatten_singleton, hflat r hr',
      List.flatMap_append, List.flatMap_singleton]

private theorem infix_of_no_hash_split {u pre rest : List ℕ} {h : ℕ}
    (hnot : h ∉ u) (hinf : u <:+: pre ++ [h] ++ rest) :
    u <:+: pre ∨ u <:+: rest := by
  obtain ⟨s, t, hEq⟩ := hinf
  by_cases hs : s.length + u.length ≤ pre.length
  · left
    have htake := congrArg (List.take pre.length) hEq
    rw [List.append_assoc pre, List.take_left] at htake
    have htake2 : (s ++ u ++ t).take pre.length =
        s ++ u ++ t.take (pre.length - (s ++ u).length) := by
      rw [List.take_append, List.take_of_length_le (by simp; omega)]
    rw [htake2] at htake
    exact ⟨s, t.take (pre.length - (s ++ u).length), htake⟩
  · by_cases hs2 : pre.length + 1 ≤ s.length
    · right
      have hdrop := congrArg (List.drop (pre.length + 1)) hEq
      have hlen1 : (pre ++ [h]).length = pre.length + 1 := by simp
      conv_rhs at hdrop => rw [← hlen1, List.drop_left]
      have hdrop2 : (s ++ u ++ t).drop (pre.length + 1) = s.drop (pre.length + 1) ++ u ++ t := by
        rw [List.append_assoc, List.drop_append_of_le_length hs2, List.append_assoc]
      rw [hdrop2] at hdrop
      exact ⟨s.drop (pre.length + 1), t, hdrop⟩
    · exfalso
      have hidx : pre.length - s.length < u.length := by omega
      have hget := congrArg (fun l => l[pre.length]?) hEq
      have hR : (pre ++ [h] ++ rest)[pre.length]? = some h := by
        rw [List.append_assoc, List.getElem?_append_right (le_refl _)]
        simp
      have hL : (s ++ u ++ t)[pre.length]? = some (u[pre.length - s.length]'hidx) := by
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx]
      rw [hL, hR] at hget
      exact hnot ((Option.some.inj hget) ▸ List.getElem_mem hidx)

private theorem infix_flatMap_hash_chunks {cs : List (List ℕ × ℕ)} {u tail : List ℕ}
    (hu : ∀ x ∈ u, x % 4 ≠ 3) (hmod : ∀ c ∈ cs, c.2 % 4 = 3)
    (hinf : u <:+: (cs.flatMap fun c => c.1 ++ [c.2]) ++ tail) :
    (∃ c ∈ cs, u <:+: c.1) ∨ u <:+: tail := by
  induction cs with
  | nil => exact Or.inr (by simpa using hinf)
  | cons c rest ih =>
    have hnot : c.2 ∉ u := not_mem_of_mod_ne (hmod c (List.mem_cons_self ..)) hu
    have hinf' : u <:+: c.1 ++ [c.2] ++ ((rest.flatMap fun c' => c'.1 ++ [c'.2]) ++ tail) := by
      simpa [List.flatMap_cons, List.append_assoc] using hinf
    rcases infix_of_no_hash_split hnot hinf' with hbody | hrest
    · exact Or.inl ⟨c, List.mem_cons_self .., hbody⟩
    · rcases ih (fun c' hc' => hmod c' (List.mem_cons_of_mem _ hc')) hrest with
        ⟨c', hc', hbody⟩ | htail
      · exact Or.inl ⟨c', List.mem_cons_of_mem _ hc', hbody⟩
      · exact Or.inr htail

/-- Every phrase of length `≥ 2` in chunk `r` is an infix either of an earlier chunk body
`cs[r'].1` (`r' < r`) or of the earlier prefix `(segs[r].take t).flatten` of the same chunk. -/
theorem infix_of_seg_phrase_gt_one {cs : List (List ℕ × ℕ)} {qs : List (List ℕ)}
    {segs : List (List (List ℕ))}
    (hqs : IsLZEndParsing (cs.flatMap fun c => c.1 ++ [c.2]) qs)
    (hmod : ∀ c ∈ cs, c.2 % 4 = 3 ∧ ∀ x ∈ c.1, x % 4 ≠ 3)
    (hlen : segs.length = cs.length)
    (hqs_eq : qs = (segs.zip cs).flatMap (fun p => p.1 ++ [[p.2.2]]))
    (hflat : ∀ r (hr : r < cs.length), (segs[r]'(hlen ▸ hr)).flatten = (cs[r]'hr).1)
    {r t : ℕ} (hr : r < cs.length) (ht : t < (segs[r]'(hlen ▸ hr)).length)
    (hgt : 1 < ((segs[r]'(hlen ▸ hr))[t]'ht).length) :
    (∃ (r' : ℕ) (hr' : r' < r),
        (segs[r]'(hlen ▸ hr))[t]'ht <:+: (cs[r']'(Nat.lt_trans hr' hr)).1) ∨
      (segs[r]'(hlen ▸ hr))[t]'ht <:+: ((segs[r]'(hlen ▸ hr)).take t).flatten := by
  have hr_seg : r < segs.length := hlen ▸ hr
  set idx0 := ((segs.take r).map fun s => s.length + 1).sum
  set idx := idx0 + t
  have hsplit_qs : qs = ((segs.take r).zip (cs.take r)).flatMap (fun p => p.1 ++ [[p.2.2]]) ++
      (segs[r]'hr_seg ++ [[(cs[r]'hr).2]]) ++
      ((segs.drop (r + 1)).zip (cs.drop (r + 1))).flatMap (fun p => p.1 ++ [[p.2.2]]) := by
    have hz : segs.zip cs = (segs.take r).zip (cs.take r) ++
        (segs[r]'hr_seg, cs[r]'hr) :: (segs.drop (r + 1)).zip (cs.drop (r + 1)) := by
      have hlen_t : (segs.take r).length = (cs.take r).length := by simp [hlen]
      have h1 : segs.drop r = segs[r]'hr_seg :: segs.drop (r + 1) :=
        List.drop_eq_getElem_cons hr_seg
      have h2 : cs.drop r = cs[r]'hr :: cs.drop (r + 1) := List.drop_eq_getElem_cons hr
      conv_lhs => rw [← List.take_append_drop r segs, ← List.take_append_drop r cs, h1, h2]
      rw [List.zip_append hlen_t, List.zip_cons_cons]
    simp only [hqs_eq, hz, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hlen_pre : (((segs.take r).zip (cs.take r)).flatMap (fun p => p.1 ++ [[p.2.2]])).length =
      idx0 := length_zip_flatMap_chunks (by simp [hlen])
  have hidx_lt : idx < qs.length := by
    rw [hsplit_qs]; simp only [List.length_append, hlen_pre]; omega
  have hqs_idx : qs[idx]'hidx_lt = (segs[r]'hr_seg)[t]'ht := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hidx_lt, hsplit_qs, List.append_assoc,
      List.getElem?_append_right (by rw [hlen_pre]; omega), hlen_pre,
      show idx - idx0 = t by omega, List.append_assoc,
      List.getElem?_append_left ht, List.getElem?_eq_getElem ht]
  have htake_idx : (qs.take idx).flatten =
      ((cs.take r).flatMap fun c => c.1 ++ [c.2]) ++ ((segs[r]'hr_seg).take t).flatten := by
    have hpre_eq := zip_take_flatMap_chunks hlen hflat hr.le
    rw [← hqs_eq] at hpre_eq
    have htake1 : qs.take idx = qs.take idx0 ++ (segs[r]'hr_seg).take t := by
      rw [hpre_eq.1]
      conv_lhs => rw [hsplit_qs]
      rw [List.append_assoc, List.take_append, hlen_pre, List.take_of_length_le (by omega),
        show idx - idx0 = t by omega, List.append_assoc, List.take_append_of_le_length ht.le]
    rw [htake1, List.flatten_append, hpre_eq.2]
  have hinf := IsLZEndParsing.isInfix_of_length_gt_one hqs (i := ⟨idx, hidx_lt⟩)
    (by simpa [hqs_idx] using hgt)
  change qs[idx]'hidx_lt <:+: (qs.take idx).flatten at hinf
  rw [hqs_idx, htake_idx] at hinf
  have hu_nohash : ∀ x ∈ (segs[r]'hr_seg)[t]'ht, x % 4 ≠ 3 := fun x hx => by
    have hx_body : x ∈ (cs[r]'hr).1 := by
      rw [← hflat r hr, List.mem_flatten]
      exact ⟨(segs[r]'hr_seg)[t]'ht, List.getElem_mem ht, hx⟩
    exact (hmod (cs[r]'hr) (List.getElem_mem hr)).2 x hx_body
  rcases infix_flatMap_hash_chunks hu_nohash
      (fun c hc => (hmod c (List.mem_of_mem_take hc)).1) hinf with ⟨c', hc', hbody⟩ | htail
  · left
    obtain ⟨r', hr'_len, hr'_eq⟩ := List.mem_iff_getElem.mp hc'
    rw [List.length_take] at hr'_len
    have hr'_lt : r' < r := by omega
    rw [List.getElem_take] at hr'_eq
    exact ⟨r', hr'_lt, hr'_eq ▸ hbody⟩
  · exact Or.inr htail

/-- If chunk `r` is parsed as a single phrase `segs[r] = [u]` with `1 < u.length`, then `u` is a
suffix of a phrase-end prefix inside some strictly earlier chunk `r' < r`. -/
theorem suffix_of_seg_singleton_gt_one {cs : List (List ℕ × ℕ)} {qs : List (List ℕ)}
    {segs : List (List (List ℕ))}
    (hqs : IsLZEndParsing (cs.flatMap fun c => c.1 ++ [c.2]) qs)
    (hmod : ∀ c ∈ cs, c.2 % 4 = 3 ∧ ∀ x ∈ c.1, x % 4 ≠ 3)
    (hlen : segs.length = cs.length)
    (hqs_eq : qs = (segs.zip cs).flatMap (fun p => p.1 ++ [[p.2.2]]))
    (hflat : ∀ r (hr : r < cs.length), (segs[r]'(hlen ▸ hr)).flatten = (cs[r]'hr).1)
    {r : ℕ} (hr : r < cs.length) {u : List ℕ}
    (hseg_eq : segs[r]'(hlen ▸ hr) = [u]) (hgt : 1 < u.length) :
    ∃ (r' : ℕ) (hr' : r' < r) (k : ℕ),
      k ≤ (segs[r']'(hlen ▸ Nat.lt_trans hr' hr)).length ∧
        u <:+ ((segs[r']'(hlen ▸ Nat.lt_trans hr' hr)).take k).flatten := by
  have hr_seg : r < segs.length := hlen ▸ hr
  let pSum : ℕ → ℕ := fun j => ((segs.take j).map fun s => s.length + 1).sum
  have hpSum_0 : pSum 0 = 0 := by simp [pSum]
  have hpSum_succ : ∀ j (hj : j < segs.length),
      pSum (j + 1) = pSum j + (segs[j]'hj).length + 1 := by
    intro j hj
    simp only [pSum, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
      List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    omega
  have hsplit_at : ∀ j (hj : j < cs.length),
      qs = ((segs.take j).zip (cs.take j)).flatMap (fun p => p.1 ++ [[p.2.2]]) ++
        (segs[j]'(hlen ▸ hj) ++ [[(cs[j]'hj).2]]) ++
        ((segs.drop (j + 1)).zip (cs.drop (j + 1))).flatMap (fun p => p.1 ++ [[p.2.2]]) := by
    intro j hj
    have hj_seg : j < segs.length := hlen ▸ hj
    have hz : segs.zip cs = (segs.take j).zip (cs.take j) ++
        (segs[j]'hj_seg, cs[j]'hj) :: (segs.drop (j + 1)).zip (cs.drop (j + 1)) := by
      have hlen_t : (segs.take j).length = (cs.take j).length := by simp [hlen]
      have h1 : segs.drop j = segs[j]'hj_seg :: segs.drop (j + 1) :=
        List.drop_eq_getElem_cons hj_seg
      have h2 : cs.drop j = cs[j]'hj :: cs.drop (j + 1) := List.drop_eq_getElem_cons hj
      conv_lhs => rw [← List.take_append_drop j segs, ← List.take_append_drop j cs, h1, h2]
      rw [List.zip_append hlen_t, List.zip_cons_cons]
    simp only [hqs_eq, hz, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hidx_lt : pSum r < qs.length := by
    rw [hsplit_at r hr]
    have hlen_pre := length_zip_flatMap_chunks (segs := segs.take r) (cs := cs.take r)
      (by simp [hlen])
    simp only [List.length_append, hlen_pre, hseg_eq, List.length_singleton]
    change pSum r < pSum r + (1 + 1) + _
    omega
  have hqs_idx : qs[pSum r]'hidx_lt = u := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hidx_lt, hsplit_at r hr, List.append_assoc]
    have hlen_pre : (((segs.take r).zip (cs.take r)).flatMap (fun p => p.1 ++ [[p.2.2]])).length =
        pSum r := length_zip_flatMap_chunks (by simp [hlen])
    rw [List.getElem?_append_right (by rw [hlen_pre]), hlen_pre, Nat.sub_self,
      List.append_assoc, hseg_eq]
    rfl
  obtain ⟨m, hm_lt, hm_suf⟩ :=
    IsLZEndParsing.exists_source_of_length_gt_one hqs (i := ⟨pSum r, hidx_lt⟩)
      (by simpa [hqs_idx] using hgt)
  change qs[pSum r]'hidx_lt <:+ (qs.take (m.1 + 1)).flatten at hm_suf
  rw [hqs_idx] at hm_suf
  have hloc : ∀ j ≤ r, m.1 < pSum j →
      ∃ r' < j, pSum r' ≤ m.1 ∧ m.1 < pSum (r' + 1) := by
    intro j hj hmj
    induction j with
    | zero => rw [hpSum_0] at hmj; omega
    | succ j ih =>
      by_cases hlt : m.1 < pSum j
      · obtain ⟨r', hr', h1, h2⟩ := ih (by omega) hlt
        exact ⟨r', by omega, h1, h2⟩
      · exact ⟨j, Nat.lt_succ_self j, by omega, hmj⟩
  obtain ⟨r', hr', hlo, hhi⟩ := hloc r (le_refl _) hm_lt
  have hr'_cs : r' < cs.length := Nat.lt_trans hr' hr
  have hr'_seg : r' < segs.length := hlen ▸ hr'_cs
  have hhi' : m.1 < pSum r' + (segs[r']'hr'_seg).length + 1 := by
    rwa [hpSum_succ r' hr'_seg] at hhi
  set d := m.1 - pSum r'
  have hd_le : d ≤ (segs[r']'hr'_seg).length := by omega
  have hu_nohash : ∀ x ∈ u, x % 4 ≠ 3 := fun x hx => by
    have hx_body : x ∈ (cs[r]'hr).1 := by
      rw [← hflat r hr, hseg_eq]; simpa using hx
    exact (hmod (cs[r]'hr) (List.getElem_mem hr)).2 x hx_body
  have htake_m : (qs.take (m.1 + 1)).flatten =
      ((cs.take r').flatMap fun c => c.1 ++ [c.2]) ++
        ((segs[r']'hr'_seg ++ [[(cs[r']'hr'_cs).2]]).take (d + 1)).flatten := by
    have hpre_eq := zip_take_flatMap_chunks hlen hflat hr'_cs.le
    rw [← hqs_eq] at hpre_eq
    have hlen_pre : (((segs.take r').zip (cs.take r')).flatMap
        (fun p => p.1 ++ [[p.2.2]])).length = pSum r' :=
      length_zip_flatMap_chunks (by simp [hlen])
    have ht1 : qs.take (m.1 + 1) =
        qs.take (pSum r') ++ (segs[r']'hr'_seg ++ [[(cs[r']'hr'_cs).2]]).take (d + 1) := by
      rw [hpre_eq.1]
      have hqs_r' := hsplit_at r' hr'_cs
      calc qs.take (m.1 + 1)
          = ((((segs.take r').zip (cs.take r')).flatMap (fun p => p.1 ++ [[p.2.2]])) ++
              (segs[r']'hr'_seg ++ [[(cs[r']'hr'_cs).2]]) ++
              ((segs.drop (r' + 1)).zip (cs.drop (r' + 1))).flatMap
                (fun p => p.1 ++ [[p.2.2]])).take (m.1 + 1) := congrArg (List.take (m.1 + 1)) hqs_r'
        _ = _ := by
            rw [List.append_assoc, List.take_append, hlen_pre, List.take_of_length_le (by omega),
              show m.1 + 1 - pSum r' = d + 1 by omega,
              List.take_append_of_le_length (by simp; omega)]
    rw [ht1, List.flatten_append, hpre_eq.2]
  rw [htake_m] at hm_suf
  have hd_lt : d < (segs[r']'hr'_seg).length := by
    by_contra hge
    have hdeq : d = (segs[r']'hr'_seg).length := by omega
    have hfull : (segs[r']'hr'_seg ++ [[(cs[r']'hr'_cs).2]]).take (d + 1) =
        segs[r']'hr'_seg ++ [[(cs[r']'hr'_cs).2]] :=
      List.take_of_length_le (by simp [hdeq])
    rw [hfull, List.flatten_append, List.flatten_singleton] at hm_suf
    have hu_ne : u ≠ [] := by intro h0; rw [h0] at hgt; simp at hgt
    have hrev_ne : u.reverse ≠ [] := fun h => hu_ne (List.reverse_eq_nil_iff.mp h)
    obtain ⟨last_u, u_rev, hrev_eq⟩ := List.exists_cons_of_ne_nil hrev_ne
    have hu_eq : u = u_rev.reverse ++ [last_u] := by
      have := congrArg List.reverse hrev_eq; simpa using this
    obtain ⟨p_suf, hp_suf⟩ := hm_suf
    rw [hu_eq, ← List.append_assoc, ← List.append_assoc] at hp_suf
    have hlast_eq : last_u = (cs[r']'hr'_cs).2 := (List.append_inj_right' hp_suf rfl) |> fun h =>
      List.singleton_inj.mp h
    exact hu_nohash last_u (by rw [hu_eq]; simp)
      (hlast_eq ▸ (hmod (cs[r']'hr'_cs) (List.getElem_mem hr'_cs)).1)
  have htake_d : (segs[r']'hr'_seg ++ [[(cs[r']'hr'_cs).2]]).take (d + 1) =
      (segs[r']'hr'_seg).take (d + 1) := List.take_append_of_le_length (by omega)
  rw [htake_d] at hm_suf
  refine ⟨r', hr', d + 1, by omega, ?_⟩
  cases r' with
  | zero => simpa using hm_suf
  | succ r'' =>
    have hcs_r : cs.take (r'' + 1) = cs.take r'' ++ [cs[r'']'(by omega)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
    rw [hcs_r, List.flatMap_append, List.flatMap_singleton, List.append_assoc] at hm_suf
    set lead := (cs.take r'').flatMap (fun c => c.1 ++ [c.2]) ++ (cs[r'']'(by omega)).1
    set hsep := (cs[r'']'(by omega)).2
    set tail := ((segs[r'' + 1]'hr'_seg).take (d + 1)).flatten
    have hm_suf' : u <:+ (lead ++ [hsep]) ++ tail := by
      simpa [lead, hsep, tail, List.append_assoc] using hm_suf
    obtain ⟨p, hp⟩ := hm_suf'
    by_cases hlen_u : u.length ≤ tail.length
    · refine ⟨tail.take (tail.length - u.length), ?_⟩
      have hdrop := congrArg (List.drop ((lead ++ [hsep]).length + (tail.length - u.length))) hp
      have hlen_p : p.length = (lead ++ [hsep]).length + (tail.length - u.length) := by
        have := congrArg List.length hp
        simp only [List.length_append, List.length_singleton] at this ⊢
        omega
      conv_lhs at hdrop => rw [← hlen_p, List.drop_left]
      have hdrop_r : ((lead ++ [hsep]) ++ tail).drop
          ((lead ++ [hsep]).length + (tail.length - u.length)) =
          tail.drop (tail.length - u.length) := by
        rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
          Nat.add_sub_cancel_left]
      rw [hdrop_r] at hdrop
      exact (congrArg (tail.take (tail.length - u.length) ++ ·) hdrop).trans
        (List.take_append_drop _ _)
    · exfalso
      have hpos : p.length ≤ lead.length := by
        have := congrArg List.length hp
        simp only [List.length_append, List.length_singleton] at this
        omega
      have hidx_u : lead.length - p.length < u.length := by
        have := congrArg List.length hp
        simp only [List.length_append, List.length_singleton] at this
        omega
      have hget := congrArg (fun l => l[lead.length]?) hp
      have hL : (p ++ u)[lead.length]? = some (u[lead.length - p.length]'hidx_u) := by
        rw [List.getElem?_append_right hpos, List.getElem?_eq_getElem hidx_u]
      have hR : ((lead ++ [hsep]) ++ tail)[lead.length]? = some hsep := by
        rw [List.append_assoc, List.getElem?_append_right (le_refl _)]
        simp
      rw [hL, hR] at hget
      exact hu_nohash hsep ((Option.some.inj hget) ▸ List.getElem_mem hidx_u)
        (hmod (cs[r'']'(by omega)) (List.getElem_mem (by omega))).1

/-! ### Small-Chunk Lower Bound Helpers (Length-3 Bodies) -/

/-- A length-3 chunk body that never appeared as an infix of any earlier chunk body requires at
least 2 body phrases (so at least 3 phrases including `#`). -/
theorem seg_len_ge_two_of_not_infix {cs : List (List ℕ × ℕ)} {qs : List (List ℕ)}
    {segs : List (List (List ℕ))}
    (hqs : IsLZEndParsing (cs.flatMap fun c => c.1 ++ [c.2]) qs)
    (hmod : ∀ c ∈ cs, c.2 % 4 = 3 ∧ ∀ x ∈ c.1, x % 4 ≠ 3)
    (hlen : segs.length = cs.length)
    (hqs_eq : qs = (segs.zip cs).flatMap (fun p => p.1 ++ [[p.2.2]]))
    (hflat : ∀ r (hr : r < cs.length), (segs[r]'(hlen ▸ hr)).flatten = (cs[r]'hr).1)
    {r : ℕ} (hr : r < cs.length) (hbody3 : (cs[r]'hr).1.length = 3)
    (hnot : ∀ (r' : ℕ) (hr' : r' < r), ¬ ((cs[r]'hr).1 <:+: (cs[r']'(Nat.lt_trans hr' hr)).1)) :
    2 ≤ (segs[r]'(hlen ▸ hr)).length := by
  by_contra hlt
  have hle : (segs[r]'(hlen ▸ hr)).length ≤ 1 := by omega
  match hseg : segs[r]'(hlen ▸ hr), hle with
  | [], _ =>
    have h0 := hflat r hr
    rw [hseg] at h0
    rw [← h0] at hbody3
    simp at hbody3
  | [q], _ =>
    have hq_eq : q = (cs[r]'hr).1 := by
      have h0 := hflat r hr
      rw [hseg] at h0
      simpa using h0
    have ht : 0 < (segs[r]'(hlen ▸ hr)).length := by simp [hseg]
    have hgt : 1 < ((segs[r]'(hlen ▸ hr))[0]'ht).length := by
      simp only [hseg, List.getElem_cons_zero, hq_eq, hbody3]; decide
    rcases infix_of_seg_phrase_gt_one hqs hmod hlen hqs_eq hflat hr ht hgt with
      ⟨r', hr', hinf⟩ | hself
    · simp only [hseg, List.getElem_cons_zero, hq_eq] at hinf
      exact hnot r' hr' hinf
    · simp only [hseg, List.getElem_cons_zero, hq_eq, List.take_zero, List.flatten_nil] at hself
      have hlen0 := hself.length_le
      simp only [List.length_nil] at hlen0
      omega

/-- A length-3 chunk body `[a, b, c]` for which neither `[a, b]` nor `[b, c]` occurs in any earlier
chunk body requires at least 3 body phrases (so at least 4 phrases including `#`). -/
theorem seg_len_ge_three_of_no_pair {cs : List (List ℕ × ℕ)} {qs : List (List ℕ)}
    {segs : List (List (List ℕ))}
    (hqs : IsLZEndParsing (cs.flatMap fun c => c.1 ++ [c.2]) qs)
    (hmod : ∀ c ∈ cs, c.2 % 4 = 3 ∧ ∀ x ∈ c.1, x % 4 ≠ 3)
    (hlen : segs.length = cs.length)
    (hqs_eq : qs = (segs.zip cs).flatMap (fun p => p.1 ++ [[p.2.2]]))
    (hflat : ∀ r (hr : r < cs.length), (segs[r]'(hlen ▸ hr)).flatten = (cs[r]'hr).1)
    (hne : ∀ r (hr : r < cs.length), ∀ q ∈ segs[r]'(hlen ▸ hr), q ≠ [])
    {r a b c : ℕ} (hr : r < cs.length) (hbody : (cs[r]'hr).1 = [a, b, c])
    (hnot1 : ∀ (r' : ℕ) (hr' : r' < r), ¬ ([a, b] <:+: (cs[r']'(Nat.lt_trans hr' hr)).1))
    (hnot2 : ∀ (r' : ℕ) (hr' : r' < r), ¬ ([b, c] <:+: (cs[r']'(Nat.lt_trans hr' hr)).1)) :
    3 ≤ (segs[r]'(hlen ▸ hr)).length := by
  by_contra hlt
  have hle : (segs[r]'(hlen ▸ hr)).length ≤ 2 := by omega
  match hseg : segs[r]'(hlen ▸ hr), hle with
  | [], _ =>
    have h0 := hflat r hr
    rw [hseg, hbody] at h0
    simp at h0
  | [q], _ =>
    have hq : q = [a, b, c] := by
      have h0 := hflat r hr
      rw [hseg, hbody] at h0
      simpa using h0
    have ht : 0 < (segs[r]'(hlen ▸ hr)).length := by simp [hseg]
    have hgt : 1 < ((segs[r]'(hlen ▸ hr))[0]'ht).length := by simp [hseg, hq]
    rcases infix_of_seg_phrase_gt_one hqs hmod hlen hqs_eq hflat hr ht hgt with
      ⟨r', hr', hinf⟩ | hself
    · simp only [hseg, List.getElem_cons_zero, hq] at hinf
      exact hnot1 r' hr' (List.IsInfix.trans ⟨[], [c], rfl⟩ hinf)
    · simp only [hseg, List.getElem_cons_zero, hq, List.take_zero, List.flatten_nil] at hself
      have := hself.length_le; simp at this
  | [q₁, q₂], _ =>
    have h0 := hflat r hr
    rw [hseg, hbody] at h0
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at h0
    have hne1 : q₁ ≠ [] := hne r hr q₁ (by rw [hseg]; simp)
    have hne2 : q₂ ≠ [] := hne r hr q₂ (by rw [hseg]; simp)
    have hlen12 : q₁.length + q₂.length = 3 := by
      have := congrArg List.length h0; simpa using this
    have hp1 : 0 < q₁.length := List.length_pos_iff.mpr hne1
    have hp2 : 0 < q₂.length := List.length_pos_iff.mpr hne2
    by_cases hlen1 : q₁.length = 2
    · have hq₁ : q₁ = [a, b] := by
        have h1 := congrArg (List.take 2) h0
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at h1
        exact h1
      have ht : 0 < (segs[r]'(hlen ▸ hr)).length := by simp [hseg]
      have hgt : 1 < ((segs[r]'(hlen ▸ hr))[0]'ht).length := by simp [hseg, hq₁]
      rcases infix_of_seg_phrase_gt_one hqs hmod hlen hqs_eq hflat hr ht hgt with
        ⟨r', hr', hinf⟩ | hself
      · simp only [hseg, List.getElem_cons_zero, hq₁] at hinf
        exact hnot1 r' hr' hinf
      · simp only [hseg, List.getElem_cons_zero, hq₁, List.take_zero, List.flatten_nil] at hself
        have := hself.length_le; simp at this
    · have hq1_len : q₁.length = 1 := by omega
      have hq₂ : q₂ = [b, c] := by
        have h1 := congrArg (List.drop 1) h0
        rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
          List.nil_append] at h1
        exact h1
      have ht : 1 < (segs[r]'(hlen ▸ hr)).length := by simp [hseg]
      have hgt : 1 < ((segs[r]'(hlen ▸ hr))[1]'ht).length := by simp [hseg, hq₂]
      rcases infix_of_seg_phrase_gt_one hqs hmod hlen hqs_eq hflat hr ht hgt with
        ⟨r', hr', hinf⟩ | hself
      · simp only [hseg, List.getElem_cons_succ, List.getElem_cons_zero, hq₂] at hinf
        exact hnot2 r' hr' hinf
      · simp only [hseg, List.getElem_cons_succ, List.getElem_cons_zero, hq₂, List.take_succ_cons,
          List.take_zero, List.flatten_cons, List.flatten_nil, List.append_nil] at hself
        have := hself.length_le
        simp only [List.length_cons, List.length_nil] at this
        omega

/-! ### Substring Properties of `blockRBody` -/

/-- An edge symbol `symEdge j` at position `p` in `blockRBody edges i` locates `j` inside
`incEdgeIndices edges i` at block `(p - 5) / 6`. -/
theorem blockRBody_edge_pos {edges : List (ℕ × ℕ)} {i p j : ℕ}
    (hp : p < (blockRBody edges i).length) (heq : (blockRBody edges i)[p]'hp = symEdge j) :
    ∃ (hp5 : 5 ≤ p) (hplt : p < 6 * (incEdgeIndices edges i).length + 5),
      (p - 5) % 6 < 3 ∧
      (incEdgeIndices edges i)[(p - 5) / 6]'(by omega) = j := by
  have hg := getElem_blockRBody edges i p hp
  have hlen := length_blockRBody edges i
  by_cases h4 : p < 4
  · have := hg.1 h4; rw [heq] at this; exact absurd this (symEdge_ne_symVertex j i)
  · by_cases he4 : p = 4
    · have := hg.2.1 he4; rw [heq] at this; exact absurd this (symEdge_ne_symDollar j)
    · by_cases hlast : p = 6 * (incEdgeIndices edges i).length + 5
      · have := hg.2.2.2 hlast; rw [heq] at this; exact absurd this (symEdge_ne_symDollar j)
      · have hp5 : 5 ≤ p := by omega
        have hplt : p < 6 * (incEdgeIndices edges i).length + 5 := by omega
        have hm := hg.2.2.1 hp5 hplt
        by_cases hrem : (p - 5) % 6 < 3
        · have he := hm.1 hrem
          rw [heq] at he
          exact ⟨hp5, hplt, hrem, symEdge_inj he.symm⟩
        · by_cases hrem5 : (p - 5) % 6 = 5
          · have := hm.2.2 hrem5; rw [heq] at this; exact absurd this (symEdge_ne_symDollar j)
          · have := hm.2.1 (by omega); rw [heq] at this
            exact absurd this (symEdge_ne_symVertex j i)

/-- No slice of length `≥ 4` occurs at two distinct positions in `blockRBody edges i`. -/
theorem blockRBody_len4_pos_unique {edges : List (ℕ × ℕ)} {i p q : ℕ}
    (hp : p + 4 ≤ (blockRBody edges i).length) (hq : q + 4 ≤ (blockRBody edges i).length)
    (heq : ∀ (d : ℕ) (hd : d < 4), (blockRBody edges i)[p + d]'(by omega) =
      (blockRBody edges i)[q + d]'(by omega)) : p = q := by
  have hlen : (blockRBody edges i).length = 6 * (incEdgeIndices edges i).length + 6 :=
    length_blockRBody edges i
  by_cases hex : ∃ (d : ℕ) (hd : d < 4), ∃ j, (blockRBody edges i)[p + d]'(by omega) = symEdge j
  · obtain ⟨d, hd, j, hpd⟩ := hex
    have hqd : (blockRBody edges i)[q + d]'(by omega) = symEdge j := (heq d hd).symm.trans hpd
    obtain ⟨hp5, hplt, hprem, hpj⟩ := blockRBody_edge_pos (by omega) hpd
    obtain ⟨hq5, hqlt, hqrem, hqj⟩ := blockRBody_edge_pos (by omega) hqd
    have hnd := nodup_incEdgeIndices edges i
    have ht_eq : (p + d - 5) / 6 = (q + d - 5) / 6 :=
      congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨(p + d - 5) / 6, by omega⟩) (a₂ := ⟨(q + d - 5) / 6, by omega⟩)
        (hpj.trans hqj.symm))
    set t := (p + d - 5) / 6
    have hp_in : 6 * t + 5 ≤ p + d ∧ p + d ≤ 6 * t + 7 := by omega
    have hq_in : 6 * t + 5 ≤ q + d ∧ q + d ≤ 6 * t + 7 := by omega
    by_contra hne
    have hchar : ∀ pos (hpos : pos < (blockRBody edges i).length),
        (blockRBody edges i)[pos]'hpos = symEdge j ↔ 6 * t + 5 ≤ pos ∧ pos ≤ 6 * t + 7 := by
      intro pos hpos
      constructor
      · intro hpe
        obtain ⟨h1, h2, h3, h4⟩ := blockRBody_edge_pos hpos hpe
        have hteq' : (pos - 5) / 6 = t :=
          congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
            (a₁ := ⟨(pos - 5) / 6, by omega⟩) (a₂ := ⟨t, by omega⟩) (h4.trans hpj.symm))
        omega
      · rintro ⟨h1, h2⟩
        have hg := (getElem_blockRBody edges i pos hpos).2.2.1 (by omega) (by omega)
        have hdiv : (pos - 5) / 6 = t := by omega
        have hrem : (pos - 5) % 6 < 3 := by omega
        have hget := hg.1 hrem
        have hpj' : (incEdgeIndices edges i)[t]'(by omega) = j := hpj
        simpa [hdiv, hpj'] using hget
    have hex_diff : ∃ (d' : ℕ) (hd' : d' < 4),
        (6 * t + 5 ≤ p + d' ∧ p + d' ≤ 6 * t + 7) ≠
        (6 * t + 5 ≤ q + d' ∧ q + d' ≤ 6 * t + 7) := by
      by_cases hlt : p < q
      · by_cases hp_lo : 6 * t + 5 ≤ p
        · refine ⟨6 * t + 7 - p, by omega, ?_⟩
          intro he
          have hiff := iff_of_eq he
          have := hiff.mp (by omega)
          omega
        · refine ⟨6 * t + 5 - p - 1, by omega, ?_⟩
          intro he
          have hiff := iff_of_eq he
          have := hiff.mpr (by omega)
          omega
      · have hgt : q < p := by omega
        by_cases hq_lo : 6 * t + 5 ≤ q
        · refine ⟨6 * t + 7 - q, by omega, ?_⟩
          intro he
          have hiff := iff_of_eq he
          have := hiff.mpr (by omega)
          omega
        · refine ⟨6 * t + 5 - q - 1, by omega, ?_⟩
          intro he
          have hiff := iff_of_eq he
          have := hiff.mp (by omega)
          omega
    obtain ⟨d', hd', hdiff⟩ := hex_diff
    apply hdiff
    apply propext
    rw [← hchar (p + d') (by omega), ← hchar (q + d') (by omega), heq d' hd']
  · have hno_edge : ∀ (d : ℕ) (hd : d < 4), ∀ j,
        (blockRBody edges i)[p + d]'(by omega) ≠ symEdge j := by
      intro d hd j h; exact hex ⟨d, hd, j, h⟩
    have hno_edge_q : ∀ (d : ℕ) (hd : d < 4), ∀ j,
        (blockRBody edges i)[q + d]'(by omega) ≠ symEdge j := by
      intro d hd j h; exact hex ⟨d, hd, j, (heq d hd).trans h⟩
    have hpos_cases : ∀ r (hr : r + 4 ≤ (blockRBody edges i).length),
        (∀ (d : ℕ) (hd : d < 4), ∀ j, (blockRBody edges i)[r + d]'(by omega) ≠ symEdge j) →
        r = 0 ∨ r = 1 ∨ r = 6 * (incEdgeIndices edges i).length + 2 := by
      intro r hr hne_r
      by_cases h0 : r = 0
      · exact Or.inl h0
      · by_cases h1 : r = 1
        · exact Or.inr (Or.inl h1)
        · by_cases hlast : r = 6 * (incEdgeIndices edges i).length + 2
          · exact Or.inr (Or.inr hlast)
          · exfalso
            have hr_lt : r < 6 * (incEdgeIndices edges i).length + 2 := by omega
            have hex_e : ∃ d < 4, 5 ≤ r + d ∧ r + d < 6 * (incEdgeIndices edges i).length + 5 ∧
                (r + d - 5) % 6 < 3 := by
              by_cases hr5 : r < 5
              · refine ⟨5 - r, by omega, by omega, by omega, by omega⟩
              · by_cases hmod3 : (r - 5) % 6 < 3
                · exact ⟨0, by decide, by omega, by omega, by omega⟩
                · refine ⟨6 - (r - 5) % 6, by omega, by omega, by omega, by omega⟩
            obtain ⟨d, hd, h5, hlt, hrem⟩ := hex_e
            have hg := (getElem_blockRBody edges i (r + d) (by omega)).2.2.1 h5 hlt
            exact hne_r d hd _ (hg.1 hrem)
    have hvp : ∀ r (hr : r + 4 ≤ (blockRBody edges i).length),
        (r = 0 → (blockRBody edges i)[r + 2]'(by omega) = symVertex i ∧
          (blockRBody edges i)[r + 3]'(by omega) = symVertex i) ∧
        (r = 1 → (blockRBody edges i)[r + 2]'(by omega) = symVertex i ∧
          (blockRBody edges i)[r + 3]'(by omega) = symDollar) ∧
        (r = 6 * (incEdgeIndices edges i).length + 2 →
          (blockRBody edges i)[r + 2]'(by omega) = symDollar ∧
          (blockRBody edges i)[r + 3]'(by omega) = symDollar) := by
      intro r hr
      refine ⟨fun h => by subst h; exact ⟨(getElem_blockRBody edges i 2 (by omega)).1 (by decide),
          (getElem_blockRBody edges i 3 (by omega)).1 (by decide)⟩,
        fun h => by subst h; exact ⟨(getElem_blockRBody edges i 3 (by omega)).1 (by decide),
          (getElem_blockRBody edges i 4 (by omega)).2.1 rfl⟩,
        fun h => by
          subst h
          refine ⟨?_, (getElem_blockRBody edges i (6 * (incEdgeIndices edges i).length + 5)
            (by omega)).2.2.2 rfl⟩
          by_cases hinc0 : (incEdgeIndices edges i).length = 0
          · have hr4 : 6 * (incEdgeIndices edges i).length + 2 + 2 = 4 := by omega
            have h4 := (getElem_blockRBody edges i 4 (by omega)).2.1 rfl
            simpa [hr4] using h4
          · have hg := (getElem_blockRBody edges i
              (6 * (incEdgeIndices edges i).length + 2 + 2) (by omega)).2.2.1
              (by omega) (by omega)
            exact hg.2.2 (by omega)⟩
    have hv_ne_d : symVertex i ≠ symDollar := symVertex_ne_symDollar i
    rcases hpos_cases p hp hno_edge with hp0 | hp1 | hplast <;>
      rcases hpos_cases q hq hno_edge_q with hq0 | hq1 | hqlast
    · omega
    · have h1 := ((hvp p hp).1 hp0).2; have h2 := ((hvp q hq).2.1 hq1).2
      exact absurd (h1.symm.trans ((heq 3 (by decide)).trans h2)) hv_ne_d
    · have h1 := ((hvp p hp).1 hp0).2; have h2 := ((hvp q hq).2.2 hqlast).2
      exact absurd (h1.symm.trans ((heq 3 (by decide)).trans h2)) hv_ne_d
    · have h1 := ((hvp p hp).2.1 hp1).2; have h2 := ((hvp q hq).1 hq0).2
      exact absurd (h2.symm.trans ((heq 3 (by decide)).symm.trans h1)) hv_ne_d
    · omega
    · have h1 := ((hvp p hp).2.1 hp1).1; have h2 := ((hvp q hq).2.2 hqlast).1
      exact absurd (h1.symm.trans ((heq 2 (by decide)).trans h2)) hv_ne_d
    · have h1 := ((hvp p hp).2.2 hplast).2; have h2 := ((hvp q hq).1 hq0).2
      exact absurd (h2.symm.trans ((heq 3 (by decide)).symm.trans h1)) hv_ne_d
    · have h1 := ((hvp p hp).2.2 hplast).1; have h2 := ((hvp q hq).2.1 hq1).1
      exact absurd (h2.symm.trans ((heq 2 (by decide)).symm.trans h1)) hv_ne_d
    · omega

/-- Any `symVertex i`-free slice of length `≥ 4` inside `blockRBody edges i` has length exactly `4`
and starts at a position `p ≡ 1 (mod 3)`. -/
theorem blockRBody_vfree_len4 {edges : List (ℕ × ℕ)} {i p len : ℕ}
    (hlen4 : 4 ≤ len) (hbound : p + len ≤ (blockRBody edges i).length)
    (hvfree : ∀ (d : ℕ) (hd : d < len), (blockRBody edges i)[p + d]'(by omega) ≠ symVertex i) :
    len = 4 ∧ p % 3 = 1 := by
  have hlen : (blockRBody edges i).length = 6 * (incEdgeIndices edges i).length + 6 :=
    length_blockRBody edges i
  have hnot_v : ∀ pos (hpos : pos < (blockRBody edges i).length),
      (blockRBody edges i)[pos]'hpos ≠ symVertex i →
      pos = 4 ∨ pos = 6 * (incEdgeIndices edges i).length + 5 ∨
        (5 ≤ pos ∧ pos < 6 * (incEdgeIndices edges i).length + 5 ∧
          ((pos - 5) % 6 < 3 ∨ (pos - 5) % 6 = 5)) := by
    intro pos hpos hne
    have hg := getElem_blockRBody edges i pos hpos
    by_cases h4 : pos < 4
    · exact absurd (hg.1 h4) hne
    · by_cases he4 : pos = 4
      · exact Or.inl he4
      · by_cases hlast : pos = 6 * (incEdgeIndices edges i).length + 5
        · exact Or.inr (Or.inl hlast)
        · have hm := hg.2.2.1 (by omega) (by omega)
          by_cases hrem : (pos - 5) % 6 < 3 ∨ (pos - 5) % 6 = 5
          · exact Or.inr (Or.inr ⟨by omega, by omega, hrem⟩)
          · exact absurd (hm.2.1 (by omega)) hne
  have hc0 := hnot_v (p + 0) (by omega) (hvfree 0 (by omega))
  have hc1 := hnot_v (p + 1) (by omega) (hvfree 1 (by omega))
  have hc2 := hnot_v (p + 2) (by omega) (hvfree 2 (by omega))
  have hc3 := hnot_v (p + 3) (by omega) (hvfree 3 (by omega))
  have hp_mod : p = 4 ∨
      (5 ≤ p ∧ p < 6 * (incEdgeIndices edges i).length + 5 ∧ (p - 5) % 6 = 5) := by
    rcases hc0 with h0 | h0 | ⟨h0a, h0b, h0c⟩
    · exact Or.inl (by omega)
    · omega
    · rcases h0c with hlt3 | heq5
      · exfalso
        rcases hc1 with h1 | h1 | ⟨_, _, h1c⟩ <;>
          rcases hc2 with h2 | h2 | ⟨_, _, h2c⟩ <;>
          rcases hc3 with h3 | h3 | ⟨_, _, h3c⟩ <;> omega
      · exact Or.inr ⟨by omega, by omega, by omega⟩
  have hmod3 : p % 3 = 1 := by
    rcases hp_mod with rfl | ⟨h1, _, h2⟩ <;> omega
  refine ⟨?_, hmod3⟩
  by_contra hne4
  have hge5 : 5 ≤ len := by omega
  have hc4 := hnot_v (p + 4) (by omega) (hvfree 4 (by omega))
  rcases hp_mod with rfl | ⟨h1, h2, h3⟩
  · rcases hc4 with h4 | h4 | ⟨_, _, h4c⟩ <;> omega
  · rcases hc4 with h4 | h4 | ⟨_, _, h4c⟩ <;> omega

/-- If `[$, e_j, e_j, e_j]` is a suffix of `(blockRBody edges i).take pos`, then `j ∈ Γ(i)` and
`pos % 3 = 2`. -/
theorem blockRBody_dollar_e3_pos {edges : List (ℕ × ℕ)} {i j pos : ℕ}
    (hpos : pos ≤ (blockRBody edges i).length)
    (hsuf : [symDollar, symEdge j, symEdge j, symEdge j] <:+ (blockRBody edges i).take pos) :
    j ∈ incEdgeIndices edges i ∧ pos % 3 = 2 := by
  have hlen4 : 4 ≤ pos := by
    have := hsuf.length_le; rw [List.length_take] at this; simp at this; omega
  obtain ⟨pre, hpre⟩ := hsuf
  have hpre_len : pre.length = pos - 4 := by
    have := congrArg List.length hpre
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_take] at this
    omega
  have hget : ∀ (d : ℕ) (hd : d < 4), (blockRBody edges i)[pos - 4 + d]'(by omega) =
      ([symDollar, symEdge j, symEdge j, symEdge j])[d]'(by simp; omega) := by
    intro d hd
    have h1 := congrArg (fun l => l[pos - 4 + d]?) hpre
    rw [List.getElem?_append_right (by omega), hpre_len, show pos - 4 + d - (pos - 4) = d by omega,
      List.getElem?_eq_getElem (by simp; omega), List.getElem?_take_of_lt (by omega),
      List.getElem?_eq_getElem (by omega)] at h1
    exact (Option.some.inj h1).symm
  have h0 : (blockRBody edges i)[pos - 4]'(by omega) = symDollar := hget 0 (by decide)
  have h1 : (blockRBody edges i)[pos - 3]'(by omega) = symEdge j := by
    simpa [show pos - 4 + 1 = pos - 3 by omega] using hget 1 (by decide)
  obtain ⟨hp5, hplt, hrem, hj_eq⟩ := blockRBody_edge_pos (by omega) h1
  have hj_mem : j ∈ incEdgeIndices edges i := hj_eq ▸ List.getElem_mem (by
    have := length_blockRBody edges i; omega)
  have hrem0 : (pos - 3 - 5) % 6 = 0 := by
    by_contra hne
    have hprev_e : 5 ≤ pos - 4 ∧ pos - 4 < 6 * (incEdgeIndices edges i).length + 5 ∧
        (pos - 4 - 5) % 6 < 3 := by omega
    have hg := (getElem_blockRBody edges i (pos - 4) (by omega)).2.2.1 hprev_e.1 hprev_e.2.1
    have hcontra := hg.1 hprev_e.2.2
    rw [h0] at hcontra
    exact symDollar_ne_symEdge _ hcontra
  exact ⟨hj_mem, by omega⟩

/-! ### Mod-3 Invariant for `R_i` Segments -/

/-- Mod-3 lower bound on a parsing `seg` of `blockRBody edges i`:
if every phrase of length `> 3` has length `4` and starts at a position `≡ 1 (mod 3)`, then:
1. `2 * d + 2 ≤ seg.length` (so `2 * d + 3 ≤ seg.length + 1`),
2. if `seg.length = 2 * d + 2`, then EVERY prefix end `(seg.take k).flatten.length` is a multiple
   of `3` (so `≡ 0 (mod 3)`). -/
theorem seg_R_mod3_bound {seg : List (List ℕ)} {d : ℕ}
    (hflat : seg.flatten.length = 6 * d + 6)
    (hstep : ∀ k (hk : k < seg.length),
      (seg[k]'hk).length ≤ 3 ∨
        ((seg[k]'hk).length = 4 ∧ (seg.take k).flatten.length % 3 = 1)) :
    2 * d + 2 ≤ seg.length ∧
      (seg.length = 2 * d + 2 → ∀ k ≤ seg.length, (seg.take k).flatten.length % 3 = 0) := by
  have hinv : ∀ k ≤ seg.length,
      (seg.take k).flatten.length ≤ 3 * k ∧
        ((∃ t < k, ∃ ht : t < seg.length, 3 < (seg[t]'ht).length) →
          (seg.take k).flatten.length + 1 ≤ 3 * k) := by
    intro k hk
    induction k with
    | zero => exact ⟨by simp, fun ⟨t, ht, _⟩ => by omega⟩
    | succ k ih =>
      obtain ⟨hle_prev, hstrict_prev⟩ := ih (by omega)
      have hk_lt : k < seg.length := by omega
      have hsucc_len : (seg.take (k + 1)).flatten.length =
          (seg.take k).flatten.length + (seg[k]'hk_lt).length := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some,
          List.flatten_append, List.flatten_singleton, List.length_append]
      rcases hstep k hk_lt with hle3 | ⟨heq4, hmod1⟩
      · refine ⟨by omega, ?_⟩
        rintro ⟨t, ht, ht_seg, hgt3⟩
        have ht_lt_k : t < k := by
          by_contra hge
          have : t = k := by omega
          subst this; omega
        have := hstrict_prev ⟨t, ht_lt_k, ht_seg, hgt3⟩
        omega
      · have hgap : (seg.take k).flatten.length + 2 ≤ 3 * k := by omega
        exact ⟨by omega, fun _ => by omega⟩
  obtain ⟨hle_all, hstrict_all⟩ := hinv seg.length (le_refl _)
  rw [List.take_length, hflat] at hle_all hstrict_all
  refine ⟨by omega, ?_⟩
  intro hlen_eq
  have hno4 : ∀ k (hk : k < seg.length), (seg[k]'hk).length ≤ 3 := by
    intro k hk
    by_contra hgt
    have := hstrict_all ⟨k, hk, hk, by omega⟩
    omega
  have hall3 : ∀ k (hk : k < seg.length), (seg[k]'hk).length = 3 := by
    have hsum : ∀ m ≤ seg.length, (seg.take m).flatten.length ≤ 3 * m := fun m hm => (hinv m hm).1
    intro k hk
    by_contra hne3
    have hle2 : (seg[k]'hk).length ≤ 2 := by have := hno4 k hk; omega
    have htail : ∀ m, k + 1 ≤ m → m ≤ seg.length → (seg.take m).flatten.length + 1 ≤ 3 * m := by
      intro m hlo hhi
      induction m with
      | zero => omega
      | succ m ih =>
        have hm_lt : m < seg.length := by omega
        have hsucc : (seg.take (m + 1)).flatten.length =
            (seg.take m).flatten.length + (seg[m]'hm_lt).length := by
          rw [List.take_add_one, List.getElem?_eq_getElem hm_lt, Option.toList_some,
            List.flatten_append, List.flatten_singleton, List.length_append]
        by_cases hmk : m = k
        · subst hmk
          have := hsum m (by omega)
          omega
        · have := ih (by omega) (by omega)
          have := hno4 m hm_lt
          omega
    have := htail seg.length (by omega) (le_refl _)
    rw [List.take_length, hflat] at this
    omega
  intro k hk
  have hk_val : (seg.take k).flatten.length = 3 * k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < seg.length := by omega
      rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some,
        List.flatten_append, List.flatten_singleton, List.length_append, ih (by omega),
        hall3 k hk_lt]
      omega
  omega

end Papers.arxiv_2302_02586
