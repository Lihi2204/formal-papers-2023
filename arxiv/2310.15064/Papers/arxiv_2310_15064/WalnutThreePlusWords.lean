module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, Arseny M. Shur, Stefan
   Zorcic, "Power-free complementary binary morphisms", arXiv:2310.15064,
   https://arxiv.org/abs/2310.15064v3, DOI: https://doi.org/10.1016/j.jcta.2024.105910. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15064.MuAndKobayashi
public import Papers.arxiv_2310_15064.TruncatedTMLemmas

/-!
# Direct `3⁺`-Freeness of 4-Letter Expansions under `truncTM`

This module proves `isThreePlusFree_truncTM_expand_of_four` inside
`namespace Papers.arxiv_2310_15064` under standard Lean axioms, directly from
`TruncatedTMLemmas` and `MuAndKobayashi` (without importing `TruncatedTM`), enabling an
independent Section 3.2 `Walnut` proof of Theorem `t:3plusfree` for `α = 3⁺`.
-/

public section

namespace Papers.arxiv_2310_15064

open PaperLib

section DirectLengthFour
private lemma getElem_truncTM_mapLetter {k : ℕ} (b : Bool) {r : ℕ}
    (hr : r < ((truncTM k).mapLetter b).length) :
    ((truncTM k).mapLetter b)[r] = xor b (TauCeti.thueMorse r) := by
  cases b <;> simp [truncTM_mapLetter_false, truncTM_mapLetter_true, List.bitCompl_def,
    List.getElem_infPrefix]

private lemma isThreePlusFree_length_le_four {w : List Bool} (hw : w.length ≤ 4)
    (h0 : w ≠ [false, false, false, false]) (h1 : w ≠ [true, true, true, true]) :
    IsExtPowerFreeWord (ExtReal.plus 3) w := by
  rw [isExtPowerFreeWord_plus_iff, List.isStrictPowerFreeWord_iff_hasBoundedPeriod]
  intro u hu p hp hlt
  rw [lt_div_iff₀ (by exact_mod_cast hp.pos : (0 : ℝ) < p)] at hlt
  have h3p : 3 * p < u.length := by exact_mod_cast hlt
  have hp_pos := hp.pos; have huw := hu.length_le; have hp1 : p = 1 := by omega
  have hw4 : w.length = 4 := by omega
  obtain rfl : u = w := hu.eq_of_length (by omega)
  subst hp1
  have hget := fun j (hj : j + 1 < u.length) ↦ hp.getElem_eq_add hj
  rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | l⟩⟩⟩⟩ <;> try (simp at hw4; done)
  have hab : a = b := hget 0 (by simp); have hbc : b = c := hget 1 (by simp)
  have hcd : c = d := hget 2 (by simp); subst hab hbc hcd; cases a <;> [exact h0 rfl; exact h1 rfl]

private lemma eq_of_truncTM_getElem_eq {k r : ℕ} {a b : Bool}
    (ha : r < ((truncTM k).mapLetter a).length)
    (hb : r < ((truncTM k).mapLetter b).length)
    (heq : ((truncTM k).mapLetter a)[r]'ha = ((truncTM k).mapLetter b)[r]'hb) : a = b := by
  rw [getElem_truncTM_mapLetter a ha, getElem_truncTM_mapLetter b hb] at heq
  cases a <;> cases b <;> simp_all

private lemma isStrictPowerFreeWord_two_of_isKPrefix {k : ℕ} {s : List Bool}
    (hs : IsKPrefix k s) : IsExtPowerFreeWord (ExtReal.plus 2) s := by
  have hinf : InfiniteWord.IsStrictPowerFreeInf 2 TauCeti.thueMorse :=
    InfiniteWord.isStrictPowerFreeInf_two_thueMorse
  have hp : List.IsStrictPowerFreeWord 2 (List.infPrefix TauCeti.thueMorse k) :=
    (InfiniteWord.isStrictPowerFreeInf_iff_forall_infPrefix.mp hinf) k
  rcases isKPrefix_iff_infPrefix.mp hs with rfl | rfl
  · exact hp
  · exact (isExtPowerFreeWord_bitCompl_iff (α := ExtReal.plus 2)).mpr hp

private lemma factor_le_two_mul_period_of_isKPrefix {k : ℕ} {s u : List Bool}
    (hs : IsKPrefix k s) (hu : u <:+: s) {p : ℕ} (hp : List.HasBoundedPeriod u p) :
    u.length ≤ 2 * p := by
  have hfree := (isStrictPowerFreeWord_two_of_isKPrefix hs).of_infix hu
  rw [isExtPowerFreeWord_plus_iff, List.isStrictPowerFreeWord_iff_hasBoundedPeriod] at hfree
  have hnot := hfree u (List.infix_refl u) p hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  by_contra hgt
  push Not at hgt
  apply hnot
  rw [lt_div_iff₀ hp_pos]
  exact_mod_cast hgt


private lemma getElem_infix_eq {β : Type*} {pref U suff W : List β}
    (hfull : pref ++ U ++ suff = W) {j i : ℕ} (hj : j < U.length) (hi : i < W.length)
    (hij : i = pref.length + j) : U[j]'hj = W[i]'hi := by
  simp only [← hfull, hij, List.append_assoc, List.getElem_append_right
    (by omega : pref.length ≤ pref.length + j), Nat.add_sub_cancel_left]
  rw [List.getElem_append_left hj]

private lemma length_expand_truncTM (k : ℕ) (w : List Bool) :
    ((truncTM k).expand w).length = w.length * k := by
  rw [(isUniformMorphism_truncTM k).length_expand w, Nat.mul_comm]

private lemma getElem_expand_truncTM_mul_add {k : ℕ} (w : List Bool)
    {q r : ℕ} (hq : q < w.length) (hr : r < k) :
    ((truncTM k).expand w)[q * k + r]'(by
      rw [length_expand_truncTM k w]
      calc q * k + r < q * k + k := by omega
        _ = (q + 1) * k := (Nat.succ_mul q k).symm
        _ ≤ w.length * k := Nat.mul_le_mul_right k hq) =
      ((truncTM k).mapLetter (w[q]'hq))[r]'(by rw [isUniformMorphism_truncTM k]; exact hr) := by
  have hunif := isUniformMorphism_truncTM k
  simp only [WordMorphism.expand_def, ← List.subst_def]
  exact List.getElem_subst_of_isUniformSubst hunif w hq hr

private lemma isKPrefix_truncTM_mapLetter (k : ℕ) (b : Bool) :
    IsKPrefix k ((truncTM k).mapLetter b) := by
  cases b <;> simp [isKPrefix_iff]

private lemma length_append_truncTM {k : ℕ} {w pref U suff : List Bool}
    (hfull : pref ++ U ++ suff = (truncTM k).expand w) :
    pref.length + U.length + suff.length = w.length * k := by
  have h1 := congrArg List.length hfull
  simpa only [List.length_append, length_expand_truncTM k w] using h1

private lemma div_lt_div_of_two_mul_lt {k : ℕ} (hk : 1 ≤ k) {w pref U suff : List Bool}
    (hfull : pref ++ U ++ suff = (truncTM k).expand w) {p : ℕ}
    (hp : List.HasBoundedPeriod U p) (h2p : 2 * p < U.length) :
    pref.length / k < (pref.length + U.length - 1) / k := by
  have hlen := length_append_truncTM hfull
  set x₀ := pref.length
  set x₁ := pref.length + U.length
  have hp1 : 1 ≤ p := hp.pos
  set a := x₀ / k
  set b := (x₁ - 1) / k
  have ha_le_b : a ≤ b := Nat.div_le_div_right (by omega)
  by_contra hnot
  have hab : a = b := by omega
  have ha_mul : a * k ≤ x₀ := Nat.div_mul_le_self x₀ k
  have hb_lt : x₁ - 1 < (b + 1) * k := by
    rw [Nat.succ_mul]; exact Nat.lt_div_mul_add hk (a := x₁ - 1)
  have hx1_le : x₁ ≤ (a + 1) * k := by rw [hab]; omega
  have ha_w : a < w.length := (Nat.mul_lt_mul_right hk).mp (by omega : a * k < w.length * k)
  let s := (truncTM k).mapLetter (w[a]'ha_w)
  have hs_len : s.length = k := isUniformMorphism_truncTM k _
  have hU_len : x₀ - a * k + U.length ≤ k := by rw [Nat.succ_mul] at hx1_le; omega
  have hU_eq : U = (s.drop (x₀ - a * k)).take U.length := by
    refine List.ext_getElem ?_ fun j hj₁ hj₂ ↦ ?_
    · rw [List.length_take, List.length_drop, hs_len]; exact (Nat.min_eq_left (by omega)).symm
    · have hj : j < U.length := hj₁
      have hidx : x₀ + j = a * k + (x₀ - a * k + j) := by omega
      have hr : x₀ - a * k + j < k := by omega
      have hW : x₀ + j < ((truncTM k).expand w).length := by
        rw [length_expand_truncTM k w]; omega
      rw [List.getElem_take, List.getElem_drop, getElem_infix_eq hfull hj hW rfl]
      refine Eq.trans ?_ (getElem_expand_truncTM_mul_add w ha_w hr)
      congr 1
  have hU_inf : U <:+: s :=
    hU_eq ▸ ((List.take_prefix _ _).isInfix).trans (List.drop_suffix _ _).isInfix
  have hle2p := factor_le_two_mul_period_of_isKPrefix (isKPrefix_truncTM_mapLetter k _) hU_inf hp
  omega


private lemma mul_add_lt_expand {k : ℕ} {w : List Bool} {j r : ℕ}
    (hj : j < w.length) (hr : r < k) :
    j * k + r < ((truncTM k).expand w).length := by
  rw [length_expand_truncTM k w]
  have h := Nat.mul_le_mul_right k hj
  rw [Nat.succ_mul] at h
  omega

private lemma not_internal_truncTM_block {k : ℕ} (hnot_pow : ¬ ∃ n : ℕ, k = 2 ^ n)
    {w : List Bool} {j₁ j₂ s : ℕ} (hj₁ : j₁ < w.length) (hj₂ : j₂ + 1 < w.length)
    (hs0 : 0 < s) (hsk : s < k)
    (hmatch : ∀ (t : ℕ) (ht : t < k),
      ((truncTM k).expand w)[j₁ * k + t]'(mul_add_lt_expand hj₁ ht) =
        ((truncTM k).expand w)[j₂ * k + (s + t)]'(by
          rw [length_expand_truncTM k w]
          have h := Nat.mul_le_mul_right k hj₂
          rw [Nat.succ_mul, Nat.add_mul, Nat.one_mul] at h
          omega)) :
    False := by
  let b₁ := (truncTM k).mapLetter (w[j₁]'hj₁)
  let s₁ := (truncTM k).mapLetter (w[j₂]'(by omega))
  let s₂ := (truncTM k).mapLetter (w[j₂ + 1]'hj₂)
  have hb1_len : b₁.length = k := isUniformMorphism_truncTM k _
  have hs1_len : s₁.length = k := isUniformMorphism_truncTM k _
  have hs2_len : s₂.length = k := isUniformMorphism_truncTM k _
  have heq_slice : b₁ = ((s₁ ++ s₂).drop s).take k := by
    have htake_len : (((s₁ ++ s₂).drop s).take k).length = k := by
      simp [List.length_take, List.length_drop, hs1_len, hs2_len]; omega
    refine List.ext_getElem (by rw [hb1_len, htake_len]) fun t ht1 _ ↦ ?_
    have htk : t < k := by rw [hb1_len] at ht1; exact ht1
    have hmt := hmatch t htk
    rw [getElem_expand_truncTM_mul_add w hj₁ htk] at hmt
    rw [List.getElem_take, List.getElem_drop]
    by_cases hst : s + t < k
    · rw [List.getElem_append_left (by rw [hs1_len]; exact hst)]
      exact hmt.trans (getElem_expand_truncTM_mul_add w (by omega : j₂ < w.length) hst)
    · rw [List.getElem_append_right (by rw [hs1_len]; omega)]
      have hidx_eq : j₂ * k + (s + t) = (j₂ + 1) * k + (s + t - k) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hmt' : b₁[t]'ht1 =
          ((truncTM k).expand w)[(j₂ + 1) * k + (s + t - k)]'(
            mul_add_lt_expand hj₂ (by omega : s + t - k < k)) := by
        refine hmt.trans ?_; congr 1
      have hmt'' := hmt'.trans
        (getElem_expand_truncTM_mul_add w hj₂ (by omega : s + t - k < k))
      refine hmt''.trans ?_; congr 1; simp only [hs1_len]
  have hcat : s₁ ++ s₂ = s₁.take s ++ b₁ ++ s₂.drop s := by
    have hdrop2 : ((s₁ ++ s₂).drop s).drop k = s₂.drop s := by
      rw [List.drop_drop, List.drop_append, List.drop_eq_nil_of_le (by rw [hs1_len]; omega),
        List.nil_append, hs1_len]
      congr 1; omega
    have hsplit_drop : (s₁ ++ s₂).drop s = b₁ ++ s₂.drop s := by
      conv_lhs => rw [← List.take_append_drop k ((s₁ ++ s₂).drop s), ← heq_slice, hdrop2]
    have hsplit_take : (s₁ ++ s₂).take s = s₁.take s :=
      List.take_append_of_le_length (by rw [hs1_len]; omega)
    rw [← List.take_append_drop s (s₁ ++ s₂), hsplit_take, hsplit_drop, List.append_assoc]
  rcases not_internal_kPrefix_concat hnot_pow (isKPrefix_truncTM_mapLetter k _)
      (isKPrefix_truncTM_mapLetter k _) (isKPrefix_truncTM_mapLetter k _) hcat with h1 | h2
  · have := congrArg List.length h1
    simp [List.length_take, hs1_len] at this; omega
  · have := congrArg List.length h2
    simp [List.length_drop, hs2_len] at this; omega


private lemma exists_odd_mul_two_pow {p : ℕ} (hp : 0 < p) :
    ∃ m n : ℕ, Odd m ∧ p = m * 2 ^ n := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    rcases Nat.even_or_odd p with hp_ev | hp_odd
    · obtain ⟨k, rfl⟩ := hp_ev
      have hpos : 0 < (k + k) / 2 := by omega
      have hhalf : (k + k) / 2 < k + k := Nat.div_lt_self hp (by decide)
      obtain ⟨m, n, hm, heq⟩ := ih ((k + k) / 2) hhalf hpos
      refine ⟨m, n + 1, hm, ?_⟩
      rw [pow_succ, ← mul_assoc, ← heq]
      omega
    · exact ⟨p, 0, hp_odd, by simp⟩

private lemma hasBoundedPeriod_bitCompl_iff {u : List Bool} {p : ℕ} :
    List.HasBoundedPeriod u.bitCompl p ↔ List.HasBoundedPeriod u p := by
  simp only [List.hasBoundedPeriod_iff_getElem, List.bitCompl_def, List.length_map,
    List.getElem_map]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun i hi ↦ Bool.not_inj (h3 i hi)⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun i hi ↦ congrArg (!·) (h3 i hi)⟩⟩

private lemma length_le_of_infix_kPrefix_period {k p m n : ℕ} {s u : List Bool}
    (hs : IsKPrefix k s) (hu : u <:+: s) (hper : List.HasBoundedPeriod u p)
    (hp_eq : p = m * 2 ^ n) (hm : Odd m) :
    u.length ≤ (m + 3) * 2 ^ n := by
  rcases isKPrefix_iff_infPrefix.mp hs with rfl | rfl
  · exact tm_factor_period_length_le hp_eq hm
      ((List.isFactorOfInf_infPrefix TauCeti.thueMorse k).of_infix hu) hper
  · rw [List.bitCompl_def] at hu
    obtain ⟨v, hv_inf, hv_eq⟩ := List.infix_map_iff.mp hu
    have hv_per : List.HasBoundedPeriod v p := by
      have h1 : List.HasBoundedPeriod (v.map (!·)) p := hv_eq ▸ hper
      exact hasBoundedPeriod_bitCompl_iff.mp (by rw [List.bitCompl_def]; exact h1)
    rw [hv_eq, List.length_map]
    exact tm_factor_period_length_le hp_eq hm
      ((List.isFactorOfInf_infPrefix TauCeti.thueMorse k).of_infix hv_inf) hv_per

private lemma infSlice_thueMorse_two (q : ℕ) :
    List.infSlice TauCeti.thueMorse q 2 = [TauCeti.thueMorse q, TauCeti.thueMorse (q + 1)] := by
  simp [List.infSlice_def, List.range_succ]

private lemma not_isFactorOfInf_pat_thueMorse (n : ℕ) (b : Bool) :
    ¬ List.IsFactorOfInf
      ([((tmMorph.pow n).mapLetter (!b))[2 ^ n - 1]'(by
          rw [length_tmMorph_pow_mapLetter]
          exact Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos)] ++
        (tmMorph.pow n).expand [!b, b, !b, !b])
      TauCeti.thueMorse := by
  set lastB := ((tmMorph.pow n).mapLetter (!b))[2 ^ n - 1]'(by
    rw [length_tmMorph_pow_mapLetter]
    exact Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos)
  set pat := [lastB] ++ (tmMorph.pow n).expand [!b, b, !b, !b]
  have hpat_len : pat.length = 4 * 2 ^ n + 1 := by simp [pat]; omega
  rintro ⟨s, hs⟩
  have hslen : List.infSlice TauCeti.thueMorse s pat.length = pat := hs
  have hfive_contra : ∀ q : ℕ,
      TauCeti.thueMorse q = !b → TauCeti.thueMorse (q + 1) = !b →
      TauCeti.thueMorse (q + 2) = b → TauCeti.thueMorse (q + 3) = !b →
      TauCeti.thueMorse (q + 4) = !b → False := by
    intro q h0 h1 _ h3 h4
    rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h0' : TauCeti.thueMorse (2 * m) = !b := by rwa [two_mul]
      have h1' : TauCeti.thueMorse (2 * m + 1) = !b := by rwa [two_mul]
      exact ThueMorse.thueMorse_two_mul_ne_succ m (h0'.trans h1'.symm)
    · have h3' : TauCeti.thueMorse (2 * (m + 2)) = !b := by
        rw [show 2 * (m + 2) = 2 * m + 1 + 3 by omega]; exact h3
      have h4' : TauCeti.thueMorse (2 * (m + 2) + 1) = !b := by
        rw [show 2 * (m + 2) + 1 = 2 * m + 1 + 4 by omega]; exact h4
      exact ThueMorse.thueMorse_two_mul_ne_succ (m + 2) (h3'.trans h4'.symm)
  cases n with
  | zero =>
    have hpat0 : List.infSlice TauCeti.thueMorse s 5 = [!b, !b, b, !b, !b] := by
      simpa [hpat_len, pat, lastB] using hslen
    have hget : ∀ (j : ℕ) (_ : j < 5),
        TauCeti.thueMorse (s + j) = ([!b, !b, b, !b, !b] : List Bool)[j]'(by simp; omega) :=
      fun j hj ↦ by
        have h := congrArg (·[j]?) hpat0
        rw [List.getElem?_eq_getElem (by rw [List.length_infSlice]; omega), List.getElem_infSlice,
          List.getElem?_eq_getElem (by simp; omega)] at h
        exact Option.some.inj h
    exact hfive_contra s (hget 0 (by omega)) (hget 1 (by omega)) (hget 2 (by omega))
      (hget 3 (by omega)) (hget 4 (by omega))
  | succ m =>
    set n := m + 1
    have hn : 1 ≤ n := by omega
    have hslice4 : List.infSlice TauCeti.thueMorse (s + 1) (4 * 2 ^ n) =
        (tmMorph.pow n).expand [!b, b, !b, !b] := by
      have hd := congrArg (List.drop 1) hslen
      rw [List.infSlice_drop, hpat_len, show 4 * 2 ^ n + 1 - 1 = 4 * 2 ^ n by omega] at hd
      simpa [pat] using hd
    set q := (s + 1) / 2 ^ n
    set r := (s + 1) % 2 ^ n
    have hr_lt : r < 2 ^ n := Nat.mod_lt (s + 1) (Nat.two_pow_pos n)
    have hs1_eq : s + 1 = q * 2 ^ n + r := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod (s + 1) (2 ^ n)).symm
    have hblock0 : List.infSlice TauCeti.thueMorse (s + 1) (2 ^ n) =
        (tmMorph.pow n).mapLetter (!b) := by
      have ht := congrArg (List.take (2 ^ n)) hslice4
      rw [List.infSlice_take, Nat.min_eq_left (by omega : 2 ^ n ≤ 4 * 2 ^ n),
        WordMorphism.expand_cons, List.take_left' (length_tmMorph_pow_mapLetter n (!b))] at ht
      exact ht
    have hblock0' : (((tmMorph.pow n).expand [TauCeti.thueMorse q,
        TauCeti.thueMorse (q + 1)]).drop r).take (2 ^ n) = (tmMorph.pow n).mapLetter (!b) := by
      rw [← infSlice_thueMorse_two q, ← infSlice_thueMorse_mul_two_pow_mul q 2 n,
        List.infSlice_drop, List.infSlice_take, ← hs1_eq]
      have hmin : min (2 ^ n) (2 * 2 ^ n - r) = 2 ^ n := Nat.min_eq_left (by omega)
      rw [hmin, hblock0]
    have hr0 : r = 0 := by
      by_cases hqq : TauCeti.thueMorse q = TauCeti.thueMorse (q + 1)
      · have h2 : [TauCeti.thueMorse q, TauCeti.thueMorse (q + 1)] =
            [TauCeti.thueMorse q, TauCeti.thueMorse q] := by rw [hqq]
        rw [h2] at hblock0'
        have hbd : r + 2 ^ n ≤ ((tmMorph.pow n).expand
            [TauCeti.thueMorse q, TauCeti.thueMorse q]).length := by
          simp only [length_tmMorph_pow_expand, List.length_cons, List.length_nil]; omega
        rcases (block_occurrences_tm_pow_eq_iff hn hbd).mp hblock0' with
          ⟨hr_z, _⟩ | ⟨hr_half, hbc⟩ | ⟨hr_end, _⟩
        · exact hr_z
        · exfalso
          have hqb : TauCeti.thueMorse q = b := by
            cases hb : TauCeti.thueMorse q <;> cases b <;> simp_all
          have hq1b : TauCeti.thueMorse (q + 1) = b := hqq.symm.trans hqb
          have hblock1 : List.infSlice TauCeti.thueMorse (s + 1 + 2 ^ n) (2 ^ n) =
              (tmMorph.pow n).mapLetter b := by
            have hd := congrArg (fun l ↦ (l.drop (2 ^ n)).take (2 ^ n)) hslice4
            rw [List.infSlice_drop, List.infSlice_take,
              Nat.min_eq_left (by omega : 2 ^ n ≤ 4 * 2 ^ n - 2 ^ n),
              WordMorphism.expand_cons, List.drop_left' (length_tmMorph_pow_mapLetter n (!b)),
              WordMorphism.expand_cons, List.take_left' (length_tmMorph_pow_mapLetter n b)] at hd
            exact hd
          have hblock1' : (((tmMorph.pow n).expand [TauCeti.thueMorse (q + 1),
              TauCeti.thueMorse (q + 2)]).drop (2 ^ (n - 1))).take (2 ^ n) =
              (tmMorph.pow n).mapLetter b := by
            rw [← infSlice_thueMorse_two (q + 1),
              ← infSlice_thueMorse_mul_two_pow_mul (q + 1) 2 n, List.infSlice_drop,
              List.infSlice_take]
            have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
              conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
            have hidx1 : (q + 1) * 2 ^ n + 2 ^ (n - 1) = s + 1 + 2 ^ n := by
              rw [hs1_eq, hr_half, Nat.add_mul, Nat.one_mul]; omega
            have hmin : min (2 ^ n) (2 * 2 ^ n - 2 ^ (n - 1)) = 2 ^ n :=
              Nat.min_eq_left (by omega)
            rw [hidx1, hmin, hblock1]
          by_cases hqq2 : TauCeti.thueMorse (q + 1) = TauCeti.thueMorse (q + 2)
          · exact ThueMorse.not_thueMorse_three_consec q ⟨hqq, hqq2⟩
          · have h2' : [TauCeti.thueMorse (q + 1), TauCeti.thueMorse (q + 2)] =
                [TauCeti.thueMorse (q + 1), !(TauCeti.thueMorse (q + 1))] := by
              cases h1 : TauCeti.thueMorse (q + 1) <;>
                cases h2 : TauCeti.thueMorse (q + 2) <;> simp_all
            rw [h2'] at hblock1'
            have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
              conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
            have hbd1 : 2 ^ (n - 1) + 2 ^ n ≤ ((tmMorph.pow n).expand
                [TauCeti.thueMorse (q + 1), !(TauCeti.thueMorse (q + 1))]).length := by
              simp only [length_tmMorph_pow_expand, List.length_cons, List.length_nil]
              have := Nat.two_pow_pos (n - 1); omega
            rcases block_occurrences_tm_pow_ne hn hbd1 hblock1' with h0 | h2n
            · have := Nat.two_pow_pos (n - 1); omega
            · have := Nat.two_pow_pos (n - 1); omega
        · omega
      · have h2 : [TauCeti.thueMorse q, TauCeti.thueMorse (q + 1)] =
            [TauCeti.thueMorse q, !(TauCeti.thueMorse q)] := by
          cases h1 : TauCeti.thueMorse q <;> cases h2 : TauCeti.thueMorse (q + 1) <;> simp_all
        rw [h2] at hblock0'
        have hbd : r + 2 ^ n ≤ ((tmMorph.pow n).expand
            [TauCeti.thueMorse q, !(TauCeti.thueMorse q)]).length := by
          simp only [length_tmMorph_pow_expand, List.length_cons, List.length_nil]; omega
        rcases block_occurrences_tm_pow_ne hn hbd hblock0' with h_z | h2n
        · exact h_z
        · omega
    have hs1_mul : s + 1 = q * 2 ^ n := by rw [hs1_eq, hr0, Nat.add_zero]
    have hq_pos : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with hq0 | hqpos
      · rw [hq0, zero_mul] at hs1_mul; omega
      · exact hqpos
    have hs_eq : s = (q - 1) * 2 ^ n + (2 ^ n - 1) := by
      have hsub : q * 2 ^ n = (q - 1) * 2 ^ n + 2 ^ n := by
        calc q * 2 ^ n = (q - 1 + 1) * 2 ^ n := by rw [Nat.sub_add_cancel hq_pos]
          _ = (q - 1) * 2 ^ n + 2 ^ n := by rw [Nat.add_mul, Nat.one_mul]
      have := Nat.two_pow_pos n
      omega
    have hblk : ∀ (j : ℕ), j < 4 → ∀ (c : Bool),
        (((tmMorph.pow n).expand [!b, b, !b, !b]).drop (j * 2 ^ n)).take (2 ^ n) =
          (tmMorph.pow n).mapLetter c →
        TauCeti.thueMorse (q + j) = c := by
      intro j hj c hc
      have hd := congrArg (fun l ↦ (l.drop (j * 2 ^ n)).take (2 ^ n)) hslice4
      have hj_le : j * 2 ^ n + 2 ^ n ≤ 4 * 2 ^ n := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
      rw [List.infSlice_drop, List.infSlice_take,
        Nat.min_eq_left (by omega : 2 ^ n ≤ 4 * 2 ^ n - j * 2 ^ n),
        hs1_mul, show q * 2 ^ n + j * 2 ^ n = (q + j) * 2 ^ n by ring,
        infSlice_thueMorse_mul_two_pow, hc] at hd
      exact tmMorph_pow_mapLetter_inj n hd
    have hq0 : TauCeti.thueMorse q = !b := hblk 0 (by omega) (!b) (by
      rw [zero_mul, List.drop_zero, WordMorphism.expand_cons,
        List.take_left' (length_tmMorph_pow_mapLetter n (!b))])
    have hq1 : TauCeti.thueMorse (q + 1) = b := hblk 1 (by omega) b (by
      rw [one_mul, WordMorphism.expand_cons,
        List.drop_left' (length_tmMorph_pow_mapLetter n (!b)),
        WordMorphism.expand_cons, List.take_left' (length_tmMorph_pow_mapLetter n b)])
    have hq2 : TauCeti.thueMorse (q + 2) = !b := hblk 2 (by omega) (!b) (by
      rw [show [!b, b, !b, !b] = [!b, b] ++ [!b, !b] from rfl, WordMorphism.expand_append,
        List.drop_left' (by simp; ring),
        WordMorphism.expand_cons, List.take_left' (length_tmMorph_pow_mapLetter n (!b))])
    have hq3 : TauCeti.thueMorse (q + 3) = !b := hblk 3 (by omega) (!b) (by
      rw [show [!b, b, !b, !b] = [!b, b, !b] ++ [!b] from rfl, WordMorphism.expand_append,
        List.drop_left' (by simp; ring), WordMorphism.expand_singleton,
        List.take_of_length_le (length_tmMorph_pow_mapLetter n (!b)).le])
    have hts : TauCeti.thueMorse s = lastB := by
      have h0 := congrArg (·[0]?) hslen
      have hpos : 0 < pat.length := by rw [hpat_len]; omega
      rw [List.getElem?_eq_getElem (by rw [List.length_infSlice]; exact hpos),
        List.getElem_infSlice, List.getElem?_eq_getElem hpos] at h0
      simpa [pat, lastB] using Option.some.inj h0
    have hts1 : TauCeti.thueMorse s =
        xor (TauCeti.thueMorse (q - 1)) (TauCeti.thueMorse (2 ^ n - 1)) := by
      rw [hs_eq]
      exact ThueMorse.thueMorse_mul_two_pow_add (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos)
    have hts2 : lastB = xor (!b) (TauCeti.thueMorse (2 ^ n - 1)) :=
      getElem_tmMorph_pow_mapLetter n (!b) (by
        rw [length_tmMorph_pow_mapLetter]; exact Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos)
    have hqm1 : TauCeti.thueMorse (q - 1) = !b := by
      have hx := hts1.symm.trans (hts.trans hts2)
      cases hq' : TauCeti.thueMorse (q - 1) <;> cases b <;>
        cases TauCeti.thueMorse (2 ^ n - 1) <;> simp_all
    have hq_sub : ∀ k, (q - 1) + (k + 1) = q + k := fun k ↦ by omega
    exact hfive_contra (q - 1) hqm1 (by rw [hq_sub 0]; exact hq0) (by rw [hq_sub 1]; exact hq1)
      (by rw [hq_sub 2]; exact hq2) (by rw [hq_sub 3]; exact hq3)

private lemma infPrefix_kPrefix_eq_expand_three {k n : ℕ} {u₁ : List Bool}
    (hu₁ : IsKPrefix k u₁) (hgt : 3 * 2 ^ n < k) :
    u₁.take (3 * 2 ^ n) = (tmMorph.pow n).expand [u₁[0]'(by rw [hu₁.length_eq]; omega),
      !(u₁[0]'(by rw [hu₁.length_eq]; omega)), !(u₁[0]'(by rw [hu₁.length_eq]; omega))] := by
  have h3 : List.infPrefix TauCeti.thueMorse (3 * 2 ^ n) =
      (tmMorph.pow n).expand [false, true, true] := by
    rw [infPrefix_thueMorse_mul_two_pow 3 n]
    have ht3 : List.infPrefix TauCeti.thueMorse 3 = [false, true, true] := by
      rw [List.infPrefix_succ, List.infPrefix_succ, List.infPrefix_one, TauCeti.thueMorse_zero,
        TauCeti.thueMorse_one, show TauCeti.thueMorse 2 = true from by
          simpa using TauCeti.thueMorse_two_pow 1]
      rfl
    rw [ht3]
  have h0pos : 0 < k := by omega
  rcases isKPrefix_iff_infPrefix.mp hu₁ with rfl | rfl
  · have h0 : (List.infPrefix TauCeti.thueMorse k)[0]'(by simp [h0pos]) = false := by
      simp [List.getElem_infPrefix, TauCeti.thueMorse_zero]
    simp only [h0, Bool.not_false, List.infPrefix_take, Nat.min_eq_left hgt.le, h3]
  · have h0 : ((List.infPrefix TauCeti.thueMorse k).bitCompl)[0]'(by
        simp [List.length_bitCompl, h0pos]) = true := by
      simp [List.bitCompl_def, List.getElem_infPrefix, TauCeti.thueMorse_zero]
    simp only [h0, Bool.not_true]
    rw [List.bitCompl_def, ← List.map_take, List.infPrefix_take, Nat.min_eq_left hgt.le,
      ← List.bitCompl_def, h3, ← tmMorph_pow_expand_bitCompl]
    rfl

private lemma getElem_of_eq_list {β : Type*} {l₁ l₂ : List β} (h : l₁ = l₂) {i : ℕ}
    (hi₁ : i < l₁.length) (hi₂ : i < l₂.length) : l₁[i]'hi₁ = l₂[i]'hi₂ := by
  subst h; rfl

private lemma truncTM_case2_m3_u0_le {k n : ℕ} {s₀ u₀ u₁ : List Bool}
    (hs₀ : IsKPrefix k s₀) (hu₀_suf : u₀ <:+ s₀)
    (hu₁_kp : IsKPrefix u₁.length u₁) (hgt_u1 : 3 * 2 ^ n < u₁.length)
    (hper : List.HasBoundedPeriod (u₀ ++ u₁) (3 * 2 ^ n)) :
    u₀.length ≤ 4 * 2 ^ n := by
  by_contra hgt_u0
  push Not at hgt_u0
  have hu0_ge : 4 * 2 ^ n + 1 ≤ u₀.length := hgt_u0
  set c := u₁[0]'(by omega)
  have hu1_take : u₁.take (3 * 2 ^ n) = (tmMorph.pow n).expand [c, !c, !c] :=
    infPrefix_kPrefix_eq_expand_three hu₁_kp hgt_u1
  set lastC := ((tmMorph.pow n).mapLetter (!c))[2 ^ n - 1]'(by
    rw [length_tmMorph_pow_mapLetter]; exact Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos)
  set pat := [lastC] ++ (tmMorph.pow n).expand [!c, c, !c, !c]
  have hpat_len : pat.length = 4 * 2 ^ n + 1 := by simp [pat]; omega
  set st := u₀.length - (4 * 2 ^ n + 1)
  have h2pow : 0 < 2 ^ n := Nat.two_pow_pos n
  have hexp1 : (tmMorph.pow n).expand [c, !c, !c] =
      (tmMorph.pow n).mapLetter c ++
        ((tmMorph.pow n).mapLetter (!c) ++ (tmMorph.pow n).mapLetter (!c)) := by
    simp [WordMorphism.expand_cons]
  have hexp_pat_hi : pat =
      ([lastC] ++ (tmMorph.pow n).mapLetter (!c)) ++ (tmMorph.pow n).expand [c, !c, !c] := by
    simp only [pat, show [!c, c, !c, !c] = [!c] ++ [c, !c, !c] from rfl,
      WordMorphism.expand_append, WordMorphism.expand_singleton, List.append_assoc]
  have hexp_pat_mid : pat =
      [lastC] ++ ((tmMorph.pow n).mapLetter (!c) ++ (tmMorph.pow n).expand [c, !c, !c]) := by
    simpa [List.append_assoc] using hexp_pat_hi
  have hmatch1 : ∀ (t : ℕ) (_ : t < 3 * 2 ^ n),
      u₀[u₀.length - 3 * 2 ^ n + t]'(by omega) =
        ((tmMorph.pow n).expand [c, !c, !c])[t]'(by simp; omega) := by
    intro t ht
    have hper1 := hper.getElem_eq_add (i := u₀.length - 3 * 2 ^ n + t) (by simp; omega)
    have hleft : (u₀ ++ u₁)[u₀.length - 3 * 2 ^ n + t]'(by simp; omega) =
        u₀[u₀.length - 3 * 2 ^ n + t]'(by omega) := List.getElem_append_left (by omega)
    have hright : (u₀ ++ u₁)[u₀.length - 3 * 2 ^ n + t + 3 * 2 ^ n]'(by simp; omega) =
        u₁[t]'(by omega) := by
      rw [List.getElem_append_right (by omega)]
      congr 1; omega
    have hu1_eq : u₁[t]'(by omega) =
        ((tmMorph.pow n).expand [c, !c, !c])[t]'(by simp; omega) := by
      have := congrArg (·[t]?) hu1_take
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_take,
        List.getElem?_eq_getElem (by simp; omega)] at this
      exact Option.some.inj this
    exact hleft.symm.trans (hper1.trans (hright.trans hu1_eq))
  have hpat_suf : pat = u₀.drop st := by
    refine List.ext_getElem (by simp [List.length_drop, hpat_len]; omega) fun j hj1 hj2 ↦ ?_
    rw [List.getElem_drop]
    have hj_lt : j < 4 * 2 ^ n + 1 := by rwa [hpat_len] at hj1
    by_cases hj_hi : 1 + 2 ^ n ≤ j
    · set t := j - (1 + 2 ^ n)
      have ht : t < 3 * 2 ^ n := by omega
      have h1 := hmatch1 t ht
      have h2 : pat[j]'hj1 = ((tmMorph.pow n).expand [c, !c, !c])[t]'(by simp; omega) := by
        rw [getElem_of_eq_list hexp_pat_hi hj1 (by simp; omega),
          List.getElem_append_right (by simp; omega)]
        congr 1; simp; omega
      rw [h2, ← h1]; congr 1; omega
    · by_cases hj0 : j = 0
      · subst hj0
        have h1 := hmatch1 (2 ^ n + (2 ^ n - 1)) (by omega)
        have hper0 := hper.getElem_eq_add (i := st) (by simp; omega)
        have hl : (u₀ ++ u₁)[st]'(by simp; omega) = u₀[st]'(by omega) :=
          List.getElem_append_left (by omega)
        have hr : (u₀ ++ u₁)[st + 3 * 2 ^ n]'(by simp; omega) =
            u₀[u₀.length - 3 * 2 ^ n + (2 ^ n + (2 ^ n - 1))]'(by omega) := by
          rw [List.getElem_append_left (by omega)]
          congr 1; omega
        have hpat0 : pat[0]'hj1 = lastC := rfl
        have hlast_eq :
            ((tmMorph.pow n).expand [c, !c, !c])[2 ^ n + (2 ^ n - 1)]'(by simp; omega) =
              lastC := by
          rw [getElem_of_eq_list hexp1 (by simp; omega) (by simp; omega),
            List.getElem_append_right (by simp), List.getElem_append_left (by simp)]
          congr 1; simp
        simp only [Nat.add_zero]
        rw [hpat0, ← hlast_eq, ← h1, ← hr, ← hper0, ← hl]
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have hj' : j' < 2 ^ n := by omega
        have hperj := hper.getElem_eq_add (i := st + (j' + 1)) (by simp; omega)
        have hl : (u₀ ++ u₁)[st + (j' + 1)]'(by simp; omega) =
            u₀[st + (j' + 1)]'(by omega) :=
          List.getElem_append_left (by omega)
        have hr : (u₀ ++ u₁)[st + (j' + 1) + 3 * 2 ^ n]'(by simp; omega) =
            u₀[u₀.length - 3 * 2 ^ n + (2 * 2 ^ n + j')]'(by omega) := by
          rw [List.getElem_append_left (by omega)]
          congr 1; omega
        have h1 := hmatch1 (2 * 2 ^ n + j') (by omega)
        have hblk2 : ((tmMorph.pow n).expand [c, !c, !c])[2 * 2 ^ n + j']'(by simp; omega) =
            ((tmMorph.pow n).mapLetter (!c))[j']'(by simp [hj']) := by
          rw [getElem_of_eq_list hexp1 (by simp; omega) (by simp; omega),
            List.getElem_append_right (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          congr 1; simp; omega
        have hpatj : pat[j' + 1]'hj1 = ((tmMorph.pow n).mapLetter (!c))[j']'(by simp [hj']) := by
          rw [getElem_of_eq_list hexp_pat_mid hj1 (by simp; omega),
            List.getElem_append_right (by simp), List.getElem_append_left (by simp [hj'])]
          congr 1
        rw [hpatj, ← hblk2, ← h1, ← hr, ← hperj, ← hl]
  have hpat_inf : pat <:+: s₀ := ((hpat_suf ▸ List.drop_suffix st u₀).trans hu₀_suf).isInfix
  rcases isKPrefix_iff_infPrefix.mp hs₀ with rfl | rfl
  · exact not_isFactorOfInf_pat_thueMorse n c
      ((List.isFactorOfInf_infPrefix TauCeti.thueMorse k).of_infix hpat_inf)
  · have hpat_compl : pat.bitCompl <:+: List.infPrefix TauCeti.thueMorse k := by
      rw [List.bitCompl_def] at hpat_inf
      obtain ⟨v, hv_inf, hv_eq⟩ := List.infix_map_iff.mp hpat_inf
      have hvv : pat.bitCompl = v := by
        rw [hv_eq, List.bitCompl_def, List.map_map]
        simp [Function.comp_def]
      rwa [hvv]
    have hlt_pow : 2 ^ n - 1 < ((tmMorph.pow n).mapLetter c).length := by
      rw [length_tmMorph_pow_mapLetter]; exact Nat.sub_lt h2pow Nat.one_pos
    have hnot_last : (!lastC) = ((tmMorph.pow n).mapLetter c)[2 ^ n - 1]'hlt_pow := by
      have hlt_not : 2 ^ n - 1 < ((tmMorph.pow n).mapLetter (!c)).length := by
        rw [length_tmMorph_pow_mapLetter]; exact Nat.sub_lt h2pow Nat.one_pos
      have h := congrArg (·[2 ^ n - 1]?) (tmMorph_pow_mapLetter_not n c)
      rw [List.getElem?_eq_getElem hlt_not, List.bitCompl_def, List.getElem?_map,
        List.getElem?_eq_getElem hlt_pow] at h
      exact (congrArg (!·) (Option.some.inj h)).trans (Bool.not_not _)
    have hpat_eq_compl : pat.bitCompl =
        ([((tmMorph.pow n).mapLetter c)[2 ^ n - 1]'hlt_pow] ++
          (tmMorph.pow n).expand [c, !c, c, c]) := by
      have hexp_bc : ((tmMorph.pow n).expand [!c, c, !c, !c]).bitCompl =
          (tmMorph.pow n).expand [c, !c, c, c] := by
        rw [← tmMorph_pow_expand_bitCompl]
        simp [List.bitCompl_def]
      have hmap_bc : List.map (fun x ↦ !x) ((tmMorph.pow n).expand [!c, c, !c, !c]) =
          ((tmMorph.pow n).expand [!c, c, !c, !c]).bitCompl := rfl
      rw [show pat = [lastC] ++ (tmMorph.pow n).expand [!c, c, !c, !c] from rfl]
      simp only [List.bitCompl_def, List.map_append, List.map_cons, List.map_nil]
      rw [hmap_bc, hexp_bc, hnot_last]
    have hforb := not_isFactorOfInf_pat_thueMorse n (!c)
    simp only [Bool.not_not] at hforb
    exact hforb
      (hpat_eq_compl ▸ (List.isFactorOfInf_infPrefix TauCeti.thueMorse k).of_infix hpat_compl)

private lemma truncTM_case2 {k : ℕ} (hk : 1 ≤ k) {w pref U suff : List Bool}
    (hfull : pref ++ U ++ suff = (truncTM k).expand w)
    {p : ℕ} (hp : List.HasBoundedPeriod U p)
    (hb_eq : (pref.length + U.length - 1) / k = pref.length / k + 1) :
    U.length ≤ 3 * p := by
  have hlen := length_append_truncTM hfull
  set x₀ := pref.length
  set x₁ := pref.length + U.length
  set a := x₀ / k
  have ha12_mul : (a + 2) * k = (a + 1) * k + k := by
    rw [show a + 2 = (a + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  have hx0_lt : x₀ < (a + 1) * k := by
    rw [Nat.succ_mul]; exact Nat.lt_div_mul_add hk (a := x₀)
  have ha_mul : a * k ≤ x₀ := Nat.div_mul_le_self x₀ k
  have hb_mul : (a + 1) * k ≤ x₁ - 1 := by
    rw [← hb_eq]; exact Nat.div_mul_le_self (x₁ - 1) k
  have hx1_le : x₁ ≤ (a + 2) * k := by
    have hlt : x₁ - 1 < ((x₁ - 1) / k) * k + k := Nat.lt_div_mul_add hk (a := x₁ - 1)
    have hb_eq' : (x₁ - 1) / k = a + 1 := hb_eq
    rw [hb_eq'] at hlt; omega
  have ha_w : a < w.length := (Nat.mul_lt_mul_right hk).mp (by omega : a * k < w.length * k)
  have ha1_w : a + 1 < w.length :=
    (Nat.mul_lt_mul_right hk).mp (by omega : (a + 1) * k < w.length * k)
  set u₀_len := (a + 1) * k - x₀
  set u₁_len := x₁ - (a + 1) * k
  have hu0_pos : 1 ≤ u₀_len := by omega
  have hu0_le : u₀_len ≤ k := by have := Nat.add_mul a 1 k; rw [Nat.one_mul] at this; omega
  have hu1_pos : 1 ≤ u₁_len := by omega
  have hu1_le : u₁_len ≤ k := by omega
  let u₀ := U.take u₀_len
  let u₁ := U.drop u₀_len
  have hu_app : u₀ ++ u₁ = U := List.take_append_drop u₀_len U
  have hu0_len : u₀.length = u₀_len := List.length_take_of_le (by omega)
  have hu1_len : u₁.length = u₁_len := by simp [u₁, List.length_drop]; omega
  let s₀ := (truncTM k).mapLetter (w[a]'ha_w)
  let s₁ := (truncTM k).mapLetter (w[a + 1]'ha1_w)
  have hs0_len : s₀.length = k := isUniformMorphism_truncTM k _
  have hs1_len : s₁.length = k := isUniformMorphism_truncTM k _
  have hu0_suf : u₀ <:+ s₀ := by
    have heq : u₀ = s₀.drop (k - u₀_len) := by
      refine List.ext_getElem (by simp [List.length_drop, hs0_len, hu0_len]; omega)
        fun t ht1 ht2 ↦ ?_
      have ht : t < u₀_len := by rwa [hu0_len] at ht1
      have hU : t < U.length := by omega
      have hW : x₀ + t < ((truncTM k).expand w).length := by rw [length_expand_truncTM k w]; omega
      rw [List.getElem_take, List.getElem_drop, getElem_infix_eq hfull hU hW rfl]
      have hr : k - u₀_len + t < k := by omega
      have hidx : x₀ + t = a * k + (k - u₀_len + t) := by
        have := Nat.add_mul a 1 k; rw [Nat.one_mul] at this; omega
      refine Eq.trans ?_ (getElem_expand_truncTM_mul_add w ha_w hr)
      congr 1
    exact heq ▸ List.drop_suffix (k - u₀_len) s₀
  have hu1_pref : u₁ = s₁.take u₁_len := by
    refine List.ext_getElem (by simp [List.length_take, hs1_len, hu1_len]; omega)
      fun t ht1 ht2 ↦ ?_
    have ht : t < u₁_len := by rwa [hu1_len] at ht1
    have hU : u₀_len + t < U.length := by omega
    have hW : (a + 1) * k + t < ((truncTM k).expand w).length := by
      rw [length_expand_truncTM k w]; omega
    rw [List.getElem_drop, List.getElem_take, getElem_infix_eq hfull hU hW (by omega)]
    exact getElem_expand_truncTM_mul_add w ha1_w (by omega)
  have hu1_kp : IsKPrefix u₁.length u₁ := by
    rw [hu1_len, hu1_pref]
    exact (isKPrefix_truncTM_mapLetter k (w[a + 1]'ha1_w)).take hu1_le
  by_cases hpu1 : u₁.length ≤ p
  · have hu0_bound : u₀.length ≤ 2 * p := by
      by_cases hpu0 : p ≤ u₀.length
      · have hu0_per : List.HasBoundedPeriod u₀ p :=
          hp.infix (hu_app ▸ List.prefix_append u₀ u₁).isInfix hpu0
        exact factor_le_two_mul_period_of_isKPrefix (isKPrefix_truncTM_mapLetter k _)
          hu0_suf.isInfix hu0_per
      · omega
    have hUlen : U.length = u₀.length + u₁.length := by rw [← hu_app, List.length_append]
    omega
  · push Not at hpu1
    have hu1_per : List.HasBoundedPeriod u₁ p :=
      hp.infix (hu_app ▸ List.suffix_append u₀ u₁).isInfix hpu1.le
    obtain ⟨m, n, hm, hp_eq⟩ := exists_odd_mul_two_pow hp.pos
    obtain ⟨hm1, hm3, hm5⟩ := kPrefix_proper_period_bound hp_eq hm hpu1 hu1_kp hu1_per
    have hUlen : U.length = u₀.length + u₁.length := by rw [← hu_app, List.length_append]
    have hm_odd : m % 2 = 1 := Nat.odd_iff.mp hm
    rcases (by omega : m = 3 ∨ m = 5 ∨ 7 ≤ m) with rfl | rfl | hm7
    · have hu1_bd : u₁.length ≤ 5 * 2 ^ n := hm3 rfl
      have hu0_bd : u₀.length ≤ 4 * 2 ^ n :=
        truncTM_case2_m3_u0_le (isKPrefix_truncTM_mapLetter k _) hu0_suf hu1_kp
          (by omega) (hu_app.symm ▸ hp_eq ▸ hp)
      omega
    · have hu1_bd : u₁.length ≤ 6 * 2 ^ n := hm5 rfl
      have hu0_bd : u₀.length ≤ 8 * 2 ^ n := by
        by_cases hpu0 : p ≤ u₀.length
        · have hu0_per : List.HasBoundedPeriod u₀ p :=
            hp.infix (hu_app ▸ List.prefix_append u₀ u₁).isInfix hpu0
          exact length_le_of_infix_kPrefix_period (isKPrefix_truncTM_mapLetter k _)
            hu0_suf.isInfix hu0_per hp_eq hm
        · omega
      omega
    · have hu1_bd : u₁.length ≤ (m + 3) * 2 ^ n :=
        length_le_of_infix_kPrefix_period hu1_kp (List.infix_refl u₁) hu1_per hp_eq hm
      have hu0_bd : u₀.length ≤ (m + 3) * 2 ^ n := by
        by_cases hpu0 : p ≤ u₀.length
        · have hu0_per : List.HasBoundedPeriod u₀ p :=
            hp.infix (hu_app ▸ List.prefix_append u₀ u₁).isInfix hpu0
          exact length_le_of_infix_kPrefix_period (isKPrefix_truncTM_mapLetter k _)
            hu0_suf.isInfix hu0_per hp_eq hm
        · have : p ≤ (m + 3) * 2 ^ n := by rw [hp_eq, add_mul]; omega
          omega
      have hsum : (m + 3) * 2 ^ n + (m + 3) * 2 ^ n < 3 * (m * 2 ^ n) := by
        have h2pow : 0 < 2 ^ n := Nat.two_pow_pos n
        nlinarith
      omega

private lemma truncTM_case3_bounds {k : ℕ} (hk : 1 ≤ k) (hnot_pow : ¬ ∃ n : ℕ, k = 2 ^ n)
    {w pref U suff : List Bool} (hfull : pref ++ U ++ suff = (truncTM k).expand w)
    {p : ℕ} (hp : List.HasBoundedPeriod U p) (hpk : p < k)
    (hb_ge : pref.length / k + 2 ≤ (pref.length + U.length - 1) / k) :
    pref.length + U.length < (pref.length / k + 2) * k + p ∧
      pref.length / k + 2 < w.length ∧
      (pref.length / k + 1) * k - pref.length < p := by
  have hlen := length_append_truncTM hfull
  have hU_pos : 1 ≤ U.length := le_trans hp.pos hp.le_length
  set x₀ := pref.length
  set x₁ := pref.length + U.length
  set a := x₀ / k
  have hp_pos : 0 < p := hp.pos
  have ha_mul : a * k ≤ x₀ := Nat.div_mul_le_self x₀ k
  have hx0_lt : x₀ < (a + 1) * k := by
    rw [Nat.succ_mul]; exact Nat.lt_div_mul_add hk (a := x₀)
  have ha2_mul : (a + 2) * k ≤ x₁ - 1 := by
    calc (a + 2) * k ≤ ((x₁ - 1) / k) * k := Nat.mul_le_mul_right k hb_ge
      _ ≤ x₁ - 1 := Nat.div_mul_le_self (x₁ - 1) k
  have ha2_w : a + 2 < w.length :=
    (Nat.mul_lt_mul_right hk).mp (by omega : (a + 2) * k < w.length * k)
  have ha1_w : a + 1 < w.length := by omega
  have ha12_mul : (a + 2) * k = (a + 1) * k + k := by
    rw [show a + 2 = (a + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  have hx1_lt : x₁ < (a + 2) * k + p := by
    by_contra hx1_ge
    push Not at hx1_ge
    refine not_internal_truncTM_block hnot_pow ha1_w ha2_w hp_pos hpk fun t ht ↦ ?_
    have hU2 : (a + 1) * k - x₀ + t + p < U.length := by omega
    have hW2 : (a + 1) * k + (p + t) < ((truncTM k).expand w).length := by
      rw [length_expand_truncTM k w]
      have h3 : (a + 3) * k ≤ w.length * k := Nat.mul_le_mul_right k (by omega : a + 3 ≤ w.length)
      have h3' : (a + 2) * k + k = (a + 3) * k := by ring
      omega
    have hper := hp.getElem_eq_add hU2
    rw [getElem_infix_eq hfull (by omega) (mul_add_lt_expand ha1_w ht) (by omega),
      getElem_infix_eq hfull hU2 hW2 (by omega)] at hper
    exact hper
  have hu0_lt : (a + 1) * k - x₀ < p := by
    by_contra hu0_ge
    push Not at hu0_ge
    set s := k - p
    have hs_pos : 0 < s := by omega
    have hs_lt : s < k := by omega
    have ha1_mul : (a + 1) * k = a * k + k := by rw [Nat.add_mul, Nat.one_mul]
    refine not_internal_truncTM_block hnot_pow ha1_w (by omega : a + 1 < w.length)
        hs_pos hs_lt fun t ht ↦ ?_
    have hU2 : a * k + s - x₀ + t + p < U.length := by omega
    have hW1 : a * k + (s + t) < ((truncTM k).expand w).length := by
      rw [length_expand_truncTM k w]
      have h1 : (a + 2) * k ≤ w.length * k := Nat.mul_le_mul_right k (by omega : a + 2 ≤ w.length)
      omega
    have hper := hp.getElem_eq_add hU2
    rw [getElem_infix_eq hfull (by omega) hW1 (by omega),
      getElem_infix_eq hfull hU2 (mul_add_lt_expand ha1_w ht) (by omega)] at hper
    exact hper.symm
  exact ⟨hx1_lt, ha2_w, hu0_lt⟩

private lemma truncTM_case3_tm_bound {k p u₀_len : ℕ} {c d : Bool}
    (hp_pos : 0 < p) (hpk : p < k) (hu0_lt : u₀_len < p)
    (hper : ∀ i : ℕ, i + p < k → TauCeti.thueMorse i = TauCeti.thueMorse (i + p))
    (hm : ∀ j : ℕ, j < u₀_len →
      xor d (TauCeti.thueMorse (k - 1 - j)) = xor c (TauCeti.thueMorse (p - 1 - j))) :
    u₀_len + k ≤ 2 * p := by
  obtain ⟨m, n, hm_odd, hp_eq⟩ := exists_odd_mul_two_pow hp_pos
  have h2pow : 0 < 2 ^ n := Nat.two_pow_pos n
  have hsub_mul : ∀ a b : ℕ, b ≤ a → (a - b) * 2 ^ n + b * 2 ^ n = a * 2 ^ n := fun a b hb ↦ by
    rw [← Nat.add_mul, Nat.sub_add_cancel hb]
  have hmp1_eq : 2 ^ n + m * 2 ^ n = (m + 1) * 2 ^ n := by ring
  have hmp2_eq : 2 * 2 ^ n + m * 2 ^ n = (m + 2) * 2 ^ n := by ring
  have hm_ne1 : m ≠ 1 := by
    rintro rfl
    rw [one_mul] at hp_eq
    have heq := hper 0 (by rw [hp_eq]; omega)
    rw [Nat.zero_add, hp_eq, TauCeti.thueMorse_zero, TauCeti.thueMorse_two_pow] at heq
    exact Bool.noConfusion heq
  have hm_mod : m % 2 = 1 := Nat.odd_iff.mp hm_odd
  have hm3 : 3 ≤ m := by omega
  have htm_m : TauCeti.thueMorse m = false := by
    have heq := hper 0 (by rw [hp_eq]; omega)
    rw [Nat.zero_add, hp_eq, TauCeti.thueMorse_zero, mul_comm m (2 ^ n),
      TauCeti.thueMorse_two_pow_mul] at heq
    exact heq.symm
  have htm_mm1 : TauCeti.thueMorse (m - 1) = true := by
    have hev : Even (m - 1) := by rw [Nat.even_iff]; omega
    have hne := ThueMorse.thueMorse_ne_succ_of_even hev
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m), htm_m] at hne
    revert hne; cases TauCeti.thueMorse (m - 1) <;> decide
  have hk_le : k ≤ (m + 2) * 2 ^ n := by
    by_contra hk_gt
    push Not at hk_gt
    have hlt1 : (m + 1) * 2 ^ n < (m + 2) * 2 ^ n := by
      have : (m + 2) * 2 ^ n = (m + 1) * 2 ^ n + 2 ^ n := by ring
      omega
    have heq1 := hper (2 ^ n) (by rw [hp_eq, hmp1_eq]; exact lt_trans hlt1 hk_gt)
    have heq2 := hper (2 * 2 ^ n) (by rw [hp_eq, hmp2_eq]; exact hk_gt)
    rw [hp_eq, hmp1_eq, TauCeti.thueMorse_two_pow, mul_comm (m + 1) (2 ^ n),
      TauCeti.thueMorse_two_pow_mul] at heq1
    rw [hp_eq, hmp2_eq, mul_comm 2 (2 ^ n), mul_comm (m + 2) (2 ^ n),
      TauCeti.thueMorse_two_pow_mul, TauCeti.thueMorse_two_pow_mul] at heq2
    have h2 : TauCeti.thueMorse 2 = true := by simpa using TauCeti.thueMorse_two_pow 1
    rw [h2] at heq2
    have hev : Even (m + 1) := by rw [Nat.even_iff]; omega
    exact ThueMorse.thueMorse_ne_succ_of_even hev (heq1.symm.trans heq2)
  have htm_mp1_of : (m + 1) * 2 ^ n < k → TauCeti.thueMorse (m + 1) = true := fun hlt ↦ by
    have heq1 := hper (2 ^ n) (by rw [hp_eq, hmp1_eq]; exact hlt)
    rw [hp_eq, hmp1_eq, TauCeti.thueMorse_two_pow, mul_comm (m + 1) (2 ^ n),
      TauCeti.thueMorse_two_pow_mul] at heq1
    exact heq1.symm
  have hti0_of : ∀ i : ℕ, TauCeti.thueMorse (i + 1) = true →
      TauCeti.thueMorse (i + 2) = true → TauCeti.thueMorse i = false := fun i h1 h2 ↦ by
    by_contra h0
    have h0' : TauCeti.thueMorse i = true := Bool.eq_true_of_not_eq_false h0
    exact ThueMorse.not_thueMorse_three_consec i ⟨h0'.trans h1.symm, h1.trans h2.symm⟩
  by_cases hu0_small : u₀_len < 2 ^ n
  · have hmul3 : (m + 3) * 2 ^ n = (m + 2) * 2 ^ n + 2 ^ n := by ring
    have hmul : (m + 3) * 2 ^ n ≤ 2 * (m * 2 ^ n) := by nlinarith
    omega
  · push Not at hu0_small
    set e := xor d (!c)
    have hslice_eq : List.infSlice TauCeti.thueMorse (k - 2 ^ n) (2 ^ n) =
        (tmMorph.pow n).mapLetter e := by
      refine List.ext_getElem (by simp) fun r hr₁ hr₂ ↦ ?_
      have hr : r < 2 ^ n := by simpa using hr₁
      rw [List.getElem_infSlice, getElem_tmMorph_pow_mapLetter n e hr₂]
      have hj : 2 ^ n - 1 - r < u₀_len := by omega
      have hmj := hm (2 ^ n - 1 - r) hj
      have hk_sub : k - 1 - (2 ^ n - 1 - r) = k - 2 ^ n + r := by
        have : 2 ^ n ≤ m * 2 ^ n := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hp_sub : p - 1 - (2 ^ n - 1 - r) = (m - 1) * 2 ^ n + r := by
        have hpm := hsub_mul m 1 (by omega)
        rw [one_mul, ← hp_eq] at hpm
        omega
      rw [hk_sub, hp_sub, ThueMorse.thueMorse_mul_two_pow_add hr, htm_mm1] at hmj
      revert hmj
      change xor d (TauCeti.thueMorse (k - 2 ^ n + r)) =
          xor c (xor true (TauCeti.thueMorse r)) →
        TauCeti.thueMorse (k - 2 ^ n + r) = xor (xor d (!c)) (TauCeti.thueMorse r)
      cases d <;> cases c <;> cases TauCeti.thueMorse r <;>
        cases TauCeti.thueMorse (k - 2 ^ n + r) <;> decide
    have hk_cases : k = (m + 1) * 2 ^ n ∨ k = (m + 2) * 2 ^ n := by
      by_contra hnot_eq
      rcases (by omega : (m * 2 ^ n < k ∧ k < (m + 1) * 2 ^ n) ∨
          ((m + 1) * 2 ^ n < k ∧ k < (m + 2) * 2 ^ n)) with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · have hn1 : 1 ≤ n := by
          by_contra hn0
          have hn_eq : n = 0 := by omega
          subst hn_eq; simp only [pow_zero, mul_one] at hlo hhi; omega
        set rem := k - m * 2 ^ n
        have hrem1 : rem < 2 ^ n := by rw [Nat.add_mul, Nat.one_mul] at hhi; omega
        have hsub_eq : (m - 1) * 2 ^ n + rem = k - 2 ^ n := by
          have := hsub_mul m 1 (by omega); rw [one_mul] at this; omega
        have hm_succ : m - 1 + 1 = m := by omega
        have hblock : (((tmMorph.pow n).expand [true, !true]).drop rem).take (2 ^ n) =
            (tmMorph.pow n).mapLetter e := by
          have h2 : [true, !true] =
              [TauCeti.thueMorse (m - 1), TauCeti.thueMorse (m - 1 + 1)] := by
            rw [htm_mm1, hm_succ, htm_m]; rfl
          rw [h2, ← infSlice_thueMorse_two (m - 1),
            ← infSlice_thueMorse_mul_two_pow_mul (m - 1) 2 n, List.infSlice_drop,
            List.infSlice_take, hsub_eq, Nat.min_eq_left (by omega : 2 ^ n ≤ 2 * 2 ^ n - rem),
            hslice_eq]
        have hbd : rem + 2 ^ n ≤ ((tmMorph.pow n).expand [true, !true]).length := by
          simp only [length_tmMorph_pow_expand, List.length_cons, List.length_nil]; omega
        rcases block_occurrences_tm_pow_ne hn1 hbd hblock with h0 | h2n <;> omega
      · have hn1 : 1 ≤ n := by
          by_contra hn0
          have hn_eq : n = 0 := by omega
          subst hn_eq; simp only [pow_zero, mul_one] at hlo hhi; omega
        have htm_mp1 := htm_mp1_of hlo
        set rem := k - (m + 1) * 2 ^ n
        have hrem1 : rem < 2 ^ n := by
          have : (m + 2) * 2 ^ n = (m + 1) * 2 ^ n + 2 ^ n := by ring
          omega
        have hsub_eq : m * 2 ^ n + rem = k - 2 ^ n := by
          have : (m + 1) * 2 ^ n = m * 2 ^ n + 2 ^ n := by ring
          omega
        have hblock : (((tmMorph.pow n).expand [false, !false]).drop rem).take (2 ^ n) =
            (tmMorph.pow n).mapLetter e := by
          have h2 : [false, !false] = [TauCeti.thueMorse m, TauCeti.thueMorse (m + 1)] := by
            rw [htm_m, htm_mp1]; rfl
          rw [h2, ← infSlice_thueMorse_two m, ← infSlice_thueMorse_mul_two_pow_mul m 2 n,
            List.infSlice_drop, List.infSlice_take, hsub_eq,
            Nat.min_eq_left (by omega : 2 ^ n ≤ 2 * 2 ^ n - rem), hslice_eq]
        have hbd : rem + 2 ^ n ≤ ((tmMorph.pow n).expand [false, !false]).length := by
          simp only [length_tmMorph_pow_expand, List.length_cons, List.length_nil]; omega
        rcases block_occurrences_tm_pow_ne hn1 hbd hblock with h0 | h2n <;> omega
    have he_val : e = TauCeti.thueMorse (k - 2 ^ n) := by
      have h0 := congrArg (·[0]?) hslice_eq
      rw [List.getElem?_eq_getElem (by rw [List.length_infSlice]; exact h2pow),
        List.getElem_infSlice, Nat.add_zero,
        List.getElem?_eq_getElem (by rw [length_tmMorph_pow_mapLetter]; exact h2pow),
        getElem_tmMorph_pow_mapLetter n e (by rw [length_tmMorph_pow_mapLetter]; exact h2pow),
        TauCeti.thueMorse_zero, Bool.xor_false] at h0
      exact (Option.some.inj h0).symm
    rcases hk_cases with rfl | rfl
    · have he_false : e = false := by
        rw [he_val, show (m + 1) * 2 ^ n - 2 ^ n = m * 2 ^ n by
          rw [Nat.add_mul, Nat.one_mul]; omega,
          mul_comm m (2 ^ n), TauCeti.thueMorse_two_pow_mul, htm_m]
      have hdc : d = !c := by
        revert he_false; change xor d (!c) = false → d = !c; cases d <;> cases c <;> decide
      by_cases hmm2 : TauCeti.thueMorse (m - 2) = true
      · have hu0_le : u₀_len ≤ 2 ^ n := by
          by_contra hu0_gt; push Not at hu0_gt
          have hm_step := hm (2 ^ n) hu0_gt
          have hk_sub : (m + 1) * 2 ^ n - 1 - 2 ^ n = (m - 1) * 2 ^ n + (2 ^ n - 1) := by
            have := hsub_mul (m + 1) 2 (by omega); rw [show m + 1 - 2 = m - 1 by omega] at this
            omega
          have hp_sub : p - 1 - 2 ^ n = (m - 2) * 2 ^ n + (2 ^ n - 1) := by
            have := hsub_mul m 2 (by omega); rw [← hp_eq] at this; omega
          rw [hk_sub, hp_sub,
            ThueMorse.thueMorse_mul_two_pow_add (Nat.sub_lt h2pow Nat.one_pos),
            ThueMorse.thueMorse_mul_two_pow_add (Nat.sub_lt h2pow Nat.one_pos),
            htm_mm1, hmm2, hdc] at hm_step
          revert hm_step; cases c <;> cases TauCeti.thueMorse (2 ^ n - 1) <;> decide
        have hsum_eq : (m + 2) * 2 ^ n = (m + 1) * 2 ^ n + 2 ^ n := by ring
        have hmul : (m + 2) * 2 ^ n ≤ 2 * p := by rw [hp_eq]; nlinarith
        omega
      · have hmm2_false : TauCeti.thueMorse (m - 2) = false :=
          Bool.eq_false_of_not_eq_true hmm2
        have hm5 : 5 ≤ m := by
          by_contra hm_lt
          have hm_eq3 : m = 3 := by omega
          subst hm_eq3
          rw [show (3 : ℕ) - 2 = 1 by decide, TauCeti.thueMorse_one] at hmm2_false
          exact Bool.noConfusion hmm2_false
        obtain ⟨i, hi_eq⟩ : ∃ i : ℕ, m = 2 * i + 5 := ⟨(m - 5) / 2, by omega⟩
        have hti1 : TauCeti.thueMorse (i + 1) = true := by
          rw [show m - 2 = 2 * (i + 1) + 1 by omega,
            TauCeti.thueMorse_two_mul_add_one] at hmm2_false
          revert hmm2_false; cases TauCeti.thueMorse (i + 1) <;> decide
        have hti2 : TauCeti.thueMorse (i + 2) = true := by
          rw [show m - 1 = 2 * (i + 2) by omega, TauCeti.thueMorse_two_mul] at htm_mm1
          exact htm_mm1
        have hti0 : TauCeti.thueMorse i = false := hti0_of i hti1 hti2
        have htm_mm4 : TauCeti.thueMorse (m - 4) = true := by
          rw [show m - 4 = 2 * i + 1 by omega, TauCeti.thueMorse_two_mul_add_one, hti0]; rfl
        have htm_mm3 : TauCeti.thueMorse (m - 3) = true := by
          rw [show m - 3 = 2 * (i + 1) by omega, TauCeti.thueMorse_two_mul, hti1]
        have hu0_le : u₀_len ≤ 3 * 2 ^ n := by
          by_contra hu0_gt; push Not at hu0_gt
          have hm_step := hm (3 * 2 ^ n) hu0_gt
          have hk_sub : (m + 1) * 2 ^ n - 1 - 3 * 2 ^ n = (m - 3) * 2 ^ n + (2 ^ n - 1) := by
            have := hsub_mul (m + 1) 4 (by omega); rw [show m + 1 - 4 = m - 3 by omega] at this
            omega
          have hp_sub : p - 1 - 3 * 2 ^ n = (m - 4) * 2 ^ n + (2 ^ n - 1) := by
            have := hsub_mul m 4 (by omega); rw [← hp_eq] at this; omega
          rw [hk_sub, hp_sub,
            ThueMorse.thueMorse_mul_two_pow_add (Nat.sub_lt h2pow Nat.one_pos),
            ThueMorse.thueMorse_mul_two_pow_add (Nat.sub_lt h2pow Nat.one_pos),
            htm_mm3, htm_mm4, hdc] at hm_step
          revert hm_step; cases c <;> cases TauCeti.thueMorse (2 ^ n - 1) <;> decide
        have hsum_eq : (m + 4) * 2 ^ n = (m + 1) * 2 ^ n + 3 * 2 ^ n := by ring
        have hmul : (m + 4) * 2 ^ n ≤ 2 * p := by rw [hp_eq]; nlinarith
        omega
    · have htm_mp1 := htm_mp1_of (by
        have : (m + 2) * 2 ^ n = (m + 1) * 2 ^ n + 2 ^ n := by ring
        omega)
      have he_true : e = true := by
        rw [he_val, show (m + 2) * 2 ^ n - 2 ^ n = (m + 1) * 2 ^ n by
          have : (m + 2) * 2 ^ n = (m + 1) * 2 ^ n + 2 ^ n := by ring
          omega, mul_comm (m + 1) (2 ^ n), TauCeti.thueMorse_two_pow_mul, htm_mp1]
      have hdc : d = c := by
        revert he_true; change xor d (!c) = true → d = c; cases d <;> cases c <;> decide
      obtain ⟨i, hi_eq⟩ : ∃ i : ℕ, m = 2 * i + 3 := ⟨(m - 3) / 2, by omega⟩
      have hti1 : TauCeti.thueMorse (i + 1) = true := by
        rw [show m - 1 = 2 * (i + 1) by omega, TauCeti.thueMorse_two_mul] at htm_mm1
        exact htm_mm1
      have hti2 : TauCeti.thueMorse (i + 2) = true := by
        rw [show m + 1 = 2 * (i + 2) by omega, TauCeti.thueMorse_two_mul] at htm_mp1
        exact htm_mp1
      have hti0 : TauCeti.thueMorse i = false := hti0_of i hti1 hti2
      have htm_mm2 : TauCeti.thueMorse (m - 2) = true := by
        rw [show m - 2 = 2 * i + 1 by omega, TauCeti.thueMorse_two_mul_add_one, hti0]; rfl
      have hu0_le : u₀_len ≤ 2 ^ n := by
        by_contra hu0_gt; push Not at hu0_gt
        have hm_step := hm (2 ^ n) hu0_gt
        have hk_sub : (m + 2) * 2 ^ n - 1 - 2 ^ n = m * 2 ^ n + (2 ^ n - 1) := by
          have : (m + 2) * 2 ^ n = m * 2 ^ n + 2 * 2 ^ n := by ring
          omega
        have hp_sub : p - 1 - 2 ^ n = (m - 2) * 2 ^ n + (2 ^ n - 1) := by
          have := hsub_mul m 2 (by omega); rw [← hp_eq] at this; omega
        rw [hk_sub, hp_sub,
          ThueMorse.thueMorse_mul_two_pow_add (Nat.sub_lt h2pow Nat.one_pos),
          ThueMorse.thueMorse_mul_two_pow_add (Nat.sub_lt h2pow Nat.one_pos),
          htm_m, htm_mm2, hdc] at hm_step
        revert hm_step; cases c <;> cases TauCeti.thueMorse (2 ^ n - 1) <;> decide
      have hsum_eq : (m + 3) * 2 ^ n = (m + 2) * 2 ^ n + 2 ^ n := by ring
      have hmul : (m + 3) * 2 ^ n ≤ 2 * p := by rw [hp_eq]; nlinarith
      omega

private lemma truncTM_case3 {k : ℕ} (hk : 1 ≤ k) (hnot_pow : ¬ ∃ n : ℕ, k = 2 ^ n)
    {w pref U suff : List Bool} (hfull : pref ++ U ++ suff = (truncTM k).expand w)
    {p : ℕ} (hp : List.HasBoundedPeriod U p) (hpk : p < k)
    (hb_ge : pref.length / k + 2 ≤ (pref.length + U.length - 1) / k) :
    U.length ≤ 3 * p := by
  have hlen := length_append_truncTM hfull
  obtain ⟨hx1_lt, ha2_w, hu0_lt⟩ := truncTM_case3_bounds hk hnot_pow hfull hp hpk hb_ge
  set x₀ := pref.length
  set x₁ := pref.length + U.length
  set a := x₀ / k
  have ha_mul : a * k ≤ x₀ := Nat.div_mul_le_self x₀ k
  have hx0_lt : x₀ < (a + 1) * k := by
    rw [Nat.succ_mul]; exact Nat.lt_div_mul_add hk (a := x₀)
  have ha2_mul : (a + 2) * k ≤ x₁ - 1 := by
    calc (a + 2) * k ≤ ((x₁ - 1) / k) * k := Nat.mul_le_mul_right k hb_ge
      _ ≤ x₁ - 1 := Nat.div_mul_le_self (x₁ - 1) k
  have ha_w : a < w.length := by omega
  have ha1_w : a + 1 < w.length := by omega
  set d := w[a]'ha_w
  set c := w[a + 1]'ha1_w
  set u₀_len := (a + 1) * k - x₀
  set u₂_len := x₁ - (a + 2) * k
  have ha12_mul : (a + 2) * k = (a + 1) * k + k := by
    rw [show a + 2 = (a + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  have hU_eq_sum : U.length = u₀_len + k + u₂_len := by omega
  have hu0_le : u₀_len ≤ k := by
    have := Nat.add_mul a 1 k; rw [Nat.one_mul] at this; omega
  have hper_tm : ∀ i : ℕ, i + p < k → TauCeti.thueMorse i = TauCeti.thueMorse (i + p) := by
    intro i hi
    have hU1 : u₀_len + i < U.length := by omega
    have hU2 : u₀_len + i + p < U.length := by omega
    have hW1 : (a + 1) * k + i < ((truncTM k).expand w).length := by
      rw [length_expand_truncTM k w]
      have h1 : (a + 2) * k ≤ w.length * k := Nat.mul_le_mul_right k ha2_w.le
      omega
    have hW2 : (a + 1) * k + (i + p) < ((truncTM k).expand w).length := by
      rw [length_expand_truncTM k w]
      have h1 : (a + 2) * k ≤ w.length * k := Nat.mul_le_mul_right k ha2_w.le
      omega
    have heq := hp.getElem_eq_add hU2
    rw [getElem_infix_eq hfull hU1 hW1 (by omega),
      getElem_infix_eq hfull hU2 hW2 (by omega),
      getElem_expand_truncTM_mul_add w ha1_w (by omega : i < k),
      getElem_expand_truncTM_mul_add w ha1_w hi,
      getElem_truncTM_mapLetter c (by rw [isUniformMorphism_truncTM k]; omega),
      getElem_truncTM_mapLetter c (by rw [isUniformMorphism_truncTM k]; omega)] at heq
    cases c <;> simp_all
  have hm_tm : ∀ j : ℕ, j < u₀_len →
      xor d (TauCeti.thueMorse (k - 1 - j)) = xor c (TauCeti.thueMorse (p - 1 - j)) := by
    intro j hj
    have hU1 : u₀_len - 1 - j < U.length := by omega
    have hU2 : u₀_len - 1 - j + p < U.length := by omega
    have hk_j : k - 1 - j < k := by omega
    have hp_j : p - 1 - j < k := by omega
    have ha1_mul : (a + 1) * k = a * k + k := by rw [Nat.add_mul, Nat.one_mul]
    have hW1 : a * k + (k - 1 - j) < ((truncTM k).expand w).length := by
      rw [length_expand_truncTM k w]; omega
    have hW2 : (a + 1) * k + (p - 1 - j) < ((truncTM k).expand w).length := by
      rw [length_expand_truncTM k w]
      have h1 : (a + 2) * k ≤ w.length * k := Nat.mul_le_mul_right k ha2_w.le
      omega
    have heq := hp.getElem_eq_add hU2
    rw [getElem_infix_eq hfull hU1 hW1 (by omega),
      getElem_infix_eq hfull hU2 hW2 (by omega),
      getElem_expand_truncTM_mul_add w ha_w hk_j,
      getElem_expand_truncTM_mul_add w ha1_w hp_j,
      getElem_truncTM_mapLetter d (by rw [isUniformMorphism_truncTM k]; exact hk_j),
      getElem_truncTM_mapLetter c (by rw [isUniformMorphism_truncTM k]; exact hp_j)] at heq
    exact heq
  have hsum_bd := truncTM_case3_tm_bound hp.pos hpk hu0_lt hper_tm hm_tm
  omega


private lemma truncTM_four_dvd_case {k : ℕ} (hk : 1 ≤ k) {w pref U suff : List Bool}
    (hw4 : w.length = 4) (h0 : w ≠ [false, false, false, false])
    (h1 : w ≠ [true, true, true, true]) (hfull : pref ++ U ++ suff = (truncTM k).expand w)
    {p : ℕ} (hp : List.HasBoundedPeriod U p) (hdvd : k ∣ p) (h3p : 3 * p < U.length) :
    False := by
  have hlen : pref.length + U.length + suff.length = 4 * k := by
    have h := length_append_truncTM hfull; rwa [hw4] at h
  rcases hdvd with ⟨c, rfl⟩
  have hp_pos := hp.pos
  have hc1 : 1 ≤ c := by by_contra hc0; simp [show c = 0 by omega] at hp_pos
  have hc_lt : c < 2 := by
    by_contra hc2
    have hge : 6 * k ≤ 3 * (k * c) := by nlinarith
    omega
  have hc_eq : c = 1 := by omega
  subst hc_eq; simp only [mul_one] at h3p hp
  have hpref_lt : pref.length ≤ k - 1 := by omega
  have h_adj : ∀ {q r : ℕ} (hq4 : q + 1 < 4), r < k → pref.length ≤ q * k + r →
      (q + 1) * k + r < pref.length + U.length →
      w[q]'(by rw [hw4]; omega) = w[q + 1]'(by rw [hw4]; omega) := by
    intro q r hq4 hr hlo hhi
    have h1k : (q + 1) * k = q * k + k := by rw [Nat.add_mul, Nat.one_mul]
    have hU1 : q * k + r - pref.length < U.length := by omega
    have hU2 : q * k + r - pref.length + k < U.length := by omega
    have hW1 : q * k + r < ((truncTM k).expand w).length :=
      mul_add_lt_expand (by rw [hw4]; omega) hr
    have hW2 : (q + 1) * k + r < ((truncTM k).expand w).length :=
      mul_add_lt_expand (by rw [hw4]; omega) hr
    have heq := hp.getElem_eq_add hU2
    rw [getElem_infix_eq hfull hU1 hW1 (by omega),
      getElem_infix_eq hfull hU2 hW2 (by omega),
      getElem_expand_truncTM_mul_add w (by rw [hw4]; omega) hr,
      getElem_expand_truncTM_mul_add w (by rw [hw4]; omega) hr] at heq
    exact eq_of_truncTM_getElem_eq _ _ heq
  have hw01 : w[0]'(by rw [hw4]; omega) = w[1]'(by rw [hw4]; omega) :=
    h_adj (q := 0) (r := k - 1) (by omega) (by omega) (by simpa using hpref_lt) (by omega)
  have hw12 : w[1]'(by rw [hw4]; omega) = w[2]'(by rw [hw4]; omega) :=
    h_adj (q := 1) (r := 0) (by omega) hk (by omega) (by omega)
  have hw23 : w[2]'(by rw [hw4]; omega) = w[3]'(by rw [hw4]; omega) :=
    h_adj (q := 2) (r := 0) (by omega) hk (by omega) (by omega)
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | l⟩⟩⟩⟩ <;> try (simp at hw4; done)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hw01 hw12 hw23
  subst hw01 hw12 hw23; cases a <;> [exact h0 rfl; exact h1 rfl]

private lemma truncTM_four_gt_not_dvd {k : ℕ} (hnot_pow : ¬ ∃ n : ℕ, k = 2 ^ n)
    {w pref U suff : List Bool} (hw4 : w.length = 4)
    (hfull : pref ++ U ++ suff = (truncTM k).expand w) {p : ℕ}
    (hp : List.HasBoundedPeriod U p) (hkp : k < p)
    (h3p : 3 * p < U.length) : False := by
  have hlen : pref.length + U.length + suff.length = 4 * k := by
    have h := length_append_truncTM hfull; rwa [hw4] at h
  have hp2k : p < 2 * k := by omega
  set s := p - k
  have hs0 : 0 < s := by omega
  have hsk : s < k := by omega
  have hpref_lt : pref.length < k := by omega
  have hend : 2 * k + p < pref.length + U.length := by omega
  refine not_internal_truncTM_block hnot_pow (j₁ := 1) (j₂ := 2) (s := s)
    (by rw [hw4]; omega) (by rw [hw4]; omega) hs0 hsk fun t ht ↦ ?_
  have hU1 : 1 * k + t - pref.length < U.length := by omega
  have hU2 : 1 * k + t - pref.length + p < U.length := by omega
  have hW1 : 1 * k + t < ((truncTM k).expand w).length :=
    mul_add_lt_expand (j := 1) (by rw [hw4]; omega) ht
  have hW2 : 2 * k + (s + t) < ((truncTM k).expand w).length := by
    rw [length_expand_truncTM k w, hw4]; omega
  have heq := hp.getElem_eq_add hU2
  rw [getElem_infix_eq hfull hU1 hW1 (by omega),
    getElem_infix_eq hfull hU2 hW2 (by omega)] at heq
  exact heq

/-- Direct `3⁺`-freeness of `(truncTM k).expand w` for any non-constant 4-letter
binary word `w` and `k ≥ 1`, proved via `TruncatedTMLemmas` without `TruncatedTM`. -/
theorem isThreePlusFree_truncTM_expand_of_four {k : ℕ} (hk : 1 ≤ k) {w : List Bool}
    (hw4 : w.length = 4) (h0 : w ≠ [false, false, false, false])
    (h1 : w ≠ [true, true, true, true]) :
    IsExtPowerFreeWord (ExtReal.plus 3) ((truncTM k).expand w) := by
  by_cases hpow : ∃ n : ℕ, k = 2 ^ n
  · rcases hpow with ⟨n, rfl⟩
    rw [truncTM_two_pow_eq_tmMorph_pow]
    exact ((tmMorph_extPowerFree (by simp; norm_num)).pow n) w
      (isThreePlusFree_length_le_four hw4.le h0 h1)
  · rw [isExtPowerFreeWord_plus_iff, List.isStrictPowerFreeWord_iff_hasBoundedPeriod]
    intro U ⟨pref, suff, hfull⟩ p hp hlt
    rw [lt_div_iff₀ (by exact_mod_cast hp.pos : (0 : ℝ) < p)] at hlt
    have h3p : 3 * p < U.length := by exact_mod_cast hlt
    have h2p : 2 * p < U.length := by have := hp.pos; omega
    by_cases hdvd : k ∣ p
    · exact truncTM_four_dvd_case hk hw4 h0 h1 hfull hp hdvd h3p
    · rcases lt_trichotomy k p with hkp | rfl | hpk
      · exact truncTM_four_gt_not_dvd hpow hw4 hfull hp hkp h3p
      · exact absurd (dvd_refl k) hdvd
      · have hdiv_lt := div_lt_div_of_two_mul_lt hk hfull hp h2p
        have hle3 : U.length ≤ 3 * p := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hdiv_lt) with hsucc | hge
          · exact truncTM_case2 hk hfull hp hsucc.symm
          · exact truncTM_case3 hk hpow hfull hp hpk (Nat.succ_le_of_lt hge)
        omega

end DirectLengthFour

end Papers.arxiv_2310_15064
