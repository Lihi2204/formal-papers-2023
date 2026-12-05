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

public import Papers.arxiv_2310_15064.ClippedBase

/-!
# Clipped Thue–Morse Shape Criteria (`l:cubefree` and `l:notcubefree`)

This module formalizes Lemmas `l:cubefree` and `l:notcubefree` from Section 2.2 of Shallit, Shur,
and Zorcic, *Power-free complementary binary morphisms* (`arXiv:2310.15064`), together with the
Section 2.3 `(3 - 1 / |v|)⁺`-free strengthening of Lemma `l:cubefree`, inside
`namespace Papers.arxiv_2310_15064` under standard Lean axioms:

1. Marker localization (`marker_pos_mod_eq`, `exists_marker_in_long_periodic`) for overlap-free
   words with `HasClippedCubefreeShape`.
2. `isExtPowerFree_clipFactorMorph_of_overlapFree`, `isExtPowerFree_clipFactorMorph_of_le`,
   `isAlmostThreeFree_clipFactorMorph`, and `isCubefree_clipFactorMorph` (Lemma `l:cubefree`).
3. `cubefree_ff`, `cubefree_ft`, `cubefree_tf`, and
   `not_isCubefree_clipFactorMorph_of_prefix_or_suffix` (Lemma `l:notcubefree`).
-/

public section

namespace Papers.arxiv_2310_15064

open PaperLib

/-! ### 1. Violation Predicates and Boundary Markers -/

section MarkersAndViolations

private def Violates (α : ExtReal) (L p : ℕ) : Prop :=
  match α with
  | .ofReal r => r ≤ (L : ℝ) / (p : ℝ)
  | .plus r => r < (L : ℝ) / (p : ℝ)

private lemma exists_violates_of_not_isExtPowerFreeWord {β : Type*} {α : ExtReal}
    {w : List β} (hw : ¬ IsExtPowerFreeWord α w) :
    ∃ (u : List β) (p : ℕ), u <:+: w ∧ List.HasBoundedPeriod u p ∧ Violates α u.length p := by
  cases α with
  | ofReal _ =>
    rw [isExtPowerFreeWord_ofReal_iff, List.isPowerFreeWord_iff_hasBoundedPeriod] at hw
    push Not at hw
    rcases hw with ⟨u, hu, p, hp, hle⟩
    exact ⟨u, p, hu, hp, hle⟩
  | plus _ =>
    rw [isExtPowerFreeWord_plus_iff, List.isStrictPowerFreeWord_iff_hasBoundedPeriod] at hw
    push Not at hw
    rcases hw with ⟨u, hu, p, hp, hlt⟩
    exact ⟨u, p, hu, hp, hlt⟩

private lemma not_violates_of_isExtPowerFreeWord {β : Type*} {α : ExtReal}
    {w : List β} (hw : IsExtPowerFreeWord α w) {u : List β} (hu : u <:+: w) {p : ℕ}
    (hp : List.HasBoundedPeriod u p) : ¬ Violates α u.length p := by
  cases α with
  | ofReal _ =>
    exact (List.isPowerFreeWord_iff_hasBoundedPeriod.mp
      (isExtPowerFreeWord_ofReal_iff.mp hw)) u hu p hp
  | plus _ =>
    exact (List.isStrictPowerFreeWord_iff_hasBoundedPeriod.mp
      (isExtPowerFreeWord_plus_iff.mp hw)) u hu p hp

private lemma Violates.mono_ratio {α : ExtReal} {L₁ p₁ L₂ p₂ : ℕ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hle : L₁ * p₂ ≤ L₂ * p₁) (hv : Violates α L₁ p₁) :
    Violates α L₂ p₂ := by
  have hdiv : (L₁ : ℝ) / (p₁ : ℝ) ≤ (L₂ : ℝ) / (p₂ : ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast hp₁) (by exact_mod_cast hp₂)]; exact_mod_cast hle
  cases α <;> [exact hv.trans hdiv; exact hv.trans_le hdiv]

/-- Boolean check for the five-letter boundary markers `00100`, `11011`, `01010`, `10101`. -/
@[expose] def isMarker (M : List Bool) : Bool :=
  M == [false, false, true, false, false] || M == [true, true, false, true, true] ||
    M == [false, true, false, true, false] || M == [true, false, true, false, true]

lemma isMarker_def (M : List Bool) :
    isMarker M =
      (M == [false, false, true, false, false] || M == [true, true, false, true, true] ||
        M == [false, true, false, true, false] || M == [true, false, true, false, true]) := rfl

/-- Boundary alignment shift (`4` for `00100`/`11011`, `3` for `01010`/`10101`). -/
@[expose] def markerShift (M : List Bool) : ℕ :=
  if M == [false, false, true, false, false] || M == [true, true, false, true, true] then 4 else 3

lemma markerShift_def (M : List Bool) :
    markerShift M =
      if M == [false, false, true, false, false] || M == [true, true, false, true, true] then 4
      else 3 := rfl

private lemma not_infix_marker_of_overlapFree {u M : List Bool} (hu : List.IsOverlapFreeWord u)
    (hno0 : ¬ ([false, false, true, false, false] <:+: u))
    (hno1 : ¬ ([true, true, false, true, true] <:+: u))
    (hM : isMarker M = true) : ¬ (M <:+: u) := by
  have hovf2 : ∀ M' : List Bool, List.HasBoundedPeriod M' 2 → M'.length = 5 → ¬ (M' <:+: u) :=
    fun M' hper hlen h ↦ by
      have hle := not_hasBoundedPeriod_two_mul_add_one_of_isOverlapFree (hu.of_infix h) hper; omega
  simp only [isMarker, Bool.or_eq_true, beq_iff_eq] at hM
  rcases hM with ((rfl | rfl) | rfl) | rfl
  · exact hno0
  · exact hno1
  · exact hovf2 _ (hasBoundedPeriod_of_bool (by decide)) rfl
  · exact hovf2 _ (hasBoundedPeriod_of_bool (by decide)) rfl

private lemma marker_offset_unique {s t : List Bool}
    (hs : s = [false, false, true, false] ∨ s = [true, true, false, true])
    (ht : t = [false, true, true, false] ∨ t = [true, false, false, true])
    {off : ℕ} (hoff : off < 4) {M : List Bool} (hM : isMarker M = true)
    (heq : ((s ++ t).drop off).take 5 = M) : 4 - off = markerShift M := by
  subst heq
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> interval_cases off <;>
    first | exact absurd hM (by decide) | decide

private lemma exists_marker_at_boundary {s t : List Bool}
    (hs : s = [false, false, true, false] ∨ s = [true, true, false, true])
    (ht : t = [false, true, true, false] ∨ t = [true, false, false, true]) :
    ∃ (off : ℕ), off ≤ 1 ∧ isMarker (((s ++ t.take 2).drop off).take 5) = true := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    first | exact ⟨0, by omega, by decide⟩ | exact ⟨1, by omega, by decide⟩

private lemma mapLetter_drop_four_eq {v : List Bool} (hk4 : 4 ≤ v.length)
    (hs : [false, false, true, false] <:+ v ∨ [true, true, false, true] <:+ v) (c : Bool) :
    ((clipFactorMorph v).mapLetter c).drop (v.length - 4) = [false, false, true, false] ∨
      ((clipFactorMorph v).mapLetter c).drop (v.length - 4) = [true, true, false, true] := by
  have hunif := isUniformMorphism_clipFactorMorph v
  have hsuf : [false, false, true, false] <:+ (clipFactorMorph v).mapLetter c ∨
      [true, true, false, true] <:+ (clipFactorMorph v).mapLetter c := by
    cases c
    · exact hs
    · exact hs.elim
        (fun h ↦ Or.inr (by simpa [List.bitCompl_def] using h.map (!·)))
        (fun h ↦ Or.inl (by simpa [List.bitCompl_def] using h.map (!·)))
  rcases hsuf with ⟨l, hl⟩ | ⟨l, hl⟩ <;> [left; right] <;>
    · have hlen : l.length = v.length - 4 := by
        have h := congrArg List.length hl; rw [List.length_append, hunif c] at h; simp at h; omega
      simp [← hl, ← hlen]

private lemma mapLetter_take_four_eq {v : List Bool}
    (hp : [false, true, true, false] <+: v ∨ [true, false, false, true] <+: v) (c : Bool) :
    ((clipFactorMorph v).mapLetter c).take 4 = [false, true, true, false] ∨
      ((clipFactorMorph v).mapLetter c).take 4 = [true, false, false, true] := by
  have hpre : [false, true, true, false] <+: (clipFactorMorph v).mapLetter c ∨
      [true, false, false, true] <+: (clipFactorMorph v).mapLetter c := by
    cases c
    · exact hp
    · exact hp.elim
        (fun h ↦ Or.inr (by simpa [List.bitCompl_def] using h.map (!·)))
        (fun h ↦ Or.inl (by simpa [List.bitCompl_def] using h.map (!·)))
  rcases hpre with ⟨r', hr'⟩ | ⟨r', hr'⟩ <;> [left; right] <;> simp [← hr']

private lemma drop_take_expand_of_in_block {β : Type*} {k : ℕ} {h : WordMorphism β}
    (hunif : IsUniformMorphism k h) (w : List β) {j r len : ℕ}
    (hj : j < w.length) (hr : r + len ≤ k) :
    ((h.expand w).drop (j * k + r)).take len = ((h.mapLetter (w[j]'hj)).drop r).take len := by
  have hle : j * k + r + len ≤ (h.expand w).length := by
    have h1 := Nat.mul_le_mul_right k hj
    rw [Nat.succ_mul] at h1
    rw [hunif.length_expand, Nat.mul_comm k w.length]; omega
  have hl1 : ((h.expand w).drop (j * k + r) |>.take len).length = len := by
    rw [List.length_take, List.length_drop]; omega
  have hl2 : ((h.mapLetter (w[j]'hj)).drop r |>.take len).length = len := by
    rw [List.length_take, List.length_drop, hunif _]; omega
  refine List.ext_getElem (hl1.trans hl2.symm) fun t ht₁ _ ↦ ?_
  have ht : t < len := by rw [hl1] at ht₁; exact ht₁
  simp only [List.getElem_take, List.getElem_drop]
  exact getElem_expand_of_isUniform hunif w (j * k + r + t) j (r + t)
    (by omega) hj (by omega) (by omega)

private lemma drop_take_expand_boundary {β : Type*} {k : ℕ} {h : WordMorphism β}
    (hunif : IsUniformMorphism k h) (w : List β) {q : ℕ} (hq1 : 1 ≤ q) (hq : q < w.length)
    (hk4 : 4 ≤ k) :
    ((h.expand w).drop (q * k - 4)).take 8 =
      ((h.mapLetter (w[q - 1]'(by omega))).drop (k - 4)) ++ ((h.mapLetter (w[q]'hq)).take 4) := by
  have hW_len : (h.expand w).length = w.length * k := by rw [hunif.length_expand, Nat.mul_comm]
  have h4qk : 4 ≤ q * k := by nlinarith
  have h8 : q * k - 4 + 8 ≤ (h.expand w).length := by
    have h1 := Nat.mul_le_mul_right k hq; rw [Nat.succ_mul] at h1; rw [hW_len]; omega
  have h4_1 : ((h.mapLetter (w[q - 1]'(by omega))).drop (k - 4)).length = 4 := by
    rw [List.length_drop, hunif _]; omega
  have h4_2 : ((h.mapLetter (w[q]'hq)).take 4).length = 4 := by
    rw [List.length_take, hunif _]; omega
  have hlen_ext : (((h.expand w).drop (q * k - 4)).take 8).length =
      (((h.mapLetter (w[q - 1]'(by omega))).drop (k - 4)) ++
        ((h.mapLetter (w[q]'hq)).take 4)).length := by
    rw [List.length_take, List.length_drop, List.length_append, h4_1, h4_2]; omega
  refine List.ext_getElem hlen_ext fun t ht₁ _ ↦ ?_
  have ht8 : t < 8 := by simp only [List.length_take] at ht₁; omega
  simp only [List.getElem_take, List.getElem_drop]
  by_cases ht4 : t < 4
  · rw [List.getElem_append_left (by rw [h4_1]; omega)]; simp only [List.getElem_drop]
    have hqk_sub : (q - 1) * k + k = q * k := by
      calc (q - 1) * k + k = (q - 1 + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
        _ = q * k := by rw [Nat.sub_add_cancel hq1]
    exact getElem_expand_of_isUniform hunif w (q * k - 4 + t) (q - 1) (k - 4 + t)
      (by omega) (by omega) (by omega) (by omega)
  · rw [List.getElem_append_right (by rw [h4_1]; omega)]; simp only [h4_1, List.getElem_take]
    exact getElem_expand_of_isUniform hunif w (q * k - 4 + t) q (t - 4)
      (by omega) hq (by omega) (by omega)

/-- Every occurrence of a boundary marker `M` inside `(clipFactorMorph v).expand w` aligns at
`(idx + markerShift M) % v.length = 0`. -/
lemma marker_pos_mod_eq {v : List Bool} (hv_ovf : List.IsOverlapFreeWord v)
    (hno0 : ¬ ([false, false, true, false, false] <:+: v))
    (hno1 : ¬ ([true, true, false, true, true] <:+: v))
    (hp : [false, true, true, false] <+: v ∨ [true, false, false, true] <+: v)
    (hs : [false, false, true, false] <:+ v ∨ [true, true, false, true] <:+ v)
    {w : List Bool} {idx : ℕ} {M : List Bool} (hM : isMarker M = true)
    (hidx : idx + 5 ≤ ((clipFactorMorph v).expand w).length)
    (heq : (((clipFactorMorph v).expand w).drop idx).take 5 = M) :
    (idx + markerShift M) % v.length = 0 := by
  have hk5 : 5 ≤ v.length := by
    rcases hp with hp | hp <;> rcases hs with hs | hs <;>
      exact five_le_length_of_disjoint_four hp hs (by decide) (by decide) (by decide)
  set k := v.length; have hk1 : 1 ≤ k := by omega
  have hunif : IsUniformMorphism k (clipFactorMorph v) := isUniformMorphism_clipFactorMorph v
  have hW_len : ((clipFactorMorph v).expand w).length = w.length * k := by
    rw [hunif.length_expand, Nat.mul_comm]
  set q := idx / k; set r := idx % k
  have hr : r < k := Nat.mod_lt idx hk1
  have hidx_eq : idx = q * k + r := by rw [Nat.mul_comm]; exact (Nat.div_add_mod idx k).symm
  have hq_w : q < w.length := (Nat.mul_lt_mul_right hk1).mp (by omega : q * k < w.length * k)
  by_cases hrk : r + 5 ≤ k
  · have hinf : M <:+: (clipFactorMorph v).mapLetter (w[q]'hq_w) := by
      rw [← heq, hidx_eq, drop_take_expand_of_in_block hunif w hq_w hrk]
      exact drop_take_infix _ r 5
    cases hwq : w[q]'hq_w
    · simp only [hwq, clipFactorMorph_false] at hinf
      exact absurd hinf (not_infix_marker_of_overlapFree hv_ovf hno0 hno1 hM)
    · simp only [hwq, clipFactorMorph_true] at hinf
      exact absurd hinf (not_infix_marker_of_overlapFree (isOverlapFreeWord_bitCompl hv_ovf)
        (fun h ↦ hno1 (by simpa [List.bitCompl_def, List.map_map, Function.comp_def,
          Bool.not_not] using h.map (!·)))
        (fun h ↦ hno0 (by simpa [List.bitCompl_def, List.map_map, Function.comp_def,
          Bool.not_not] using h.map (!·))) hM)
  · have hq1_mul : (q + 1) * k = q * k + k := by rw [Nat.add_mul, Nat.one_mul]
    have hq1_w : q + 1 < w.length := (Nat.mul_lt_mul_right hk1).mp (by
      have h1 : (q + 1) * k < idx + 5 := by omega
      omega)
    set off := r + 4 - k; have hoff : off < 4 := by omega
    have hidx_b : idx = (q + 1) * k - 4 + off := by omega
    have h8 := drop_take_expand_boundary hunif w (q := q + 1) (Nat.succ_pos q) hq1_w (by omega)
    have h8' : (((clipFactorMorph v).expand w).drop ((q + 1) * k - 4)).take 8 =
        ((clipFactorMorph v).mapLetter (w[q]'hq_w)).drop (k - 4) ++
          ((clipFactorMorph v).mapLetter (w[q + 1]'hq1_w)).take 4 := by
      simpa [Nat.add_sub_cancel] using h8
    have hM_eq : (((((clipFactorMorph v).mapLetter (w[q]'hq_w)).drop (k - 4)) ++
        ((clipFactorMorph v).mapLetter (w[q + 1]'hq1_w)).take 4).drop off).take 5 = M := by
      rw [← h8', List.drop_take, List.drop_drop, List.take_take,
        Nat.min_eq_left (by omega : 5 ≤ 8 - off), ← hidx_b, heq]
    have hshift := marker_offset_unique (mapLetter_drop_four_eq (by omega) hs _)
      (mapLetter_take_four_eq hp _) hoff hM hM_eq
    have hsum : idx + markerShift M = (q + 1) * k := by rw [← hshift, hidx_eq]; omega
    change (idx + markerShift M) % k = 0
    rw [hsum, Nat.mul_mod_left]

private lemma slice_length_le_two_mul_of_in_block {k p : ℕ} {h : WordMorphism Bool}
    {w pref U suff : List Bool} (hunif : IsUniformMorphism k h)
    (hovf : ∀ j (hj : j < w.length), List.IsOverlapFreeWord (h.mapLetter (w[j]'hj)))
    (hfull : pref ++ U ++ suff = h.expand w)
    (hper : List.HasBoundedPeriod U p) {j s₁ s₂ : ℕ} (hj : j < w.length)
    (hx₀ : pref.length ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hx₁ : s₂ ≤ pref.length + U.length)
    (hj₁ : j * k ≤ s₁) (hj₂ : s₂ ≤ (j + 1) * k) : s₂ - s₁ ≤ 2 * p := by
  have hjk : (j + 1) * k = j * k + k := by rw [Nat.add_mul, Nat.one_mul]
  have hS_eq : (U.drop (s₁ - pref.length)).take (s₂ - s₁) =
      ((h.mapLetter (w[j]'hj)).drop (s₁ - j * k)).take (s₂ - s₁) := by
    rw [drop_take_infix_eq hfull (by omega : s₁ - pref.length + (s₂ - s₁) ≤ U.length),
      show pref.length + (s₁ - pref.length) = j * k + (s₁ - j * k) by omega]
    exact drop_take_expand_of_in_block hunif w hj (by omega)
  by_contra hgt
  have hp_len : p ≤ ((U.drop (s₁ - pref.length)).take (s₂ - s₁)).length := by
    rw [List.length_take, List.length_drop]; omega
  have hS_per := hper.infix (drop_take_infix U (s₁ - pref.length) (s₂ - s₁)) hp_len
  have hle := not_hasBoundedPeriod_two_mul_add_one_of_isOverlapFree
    ((hovf j hj).of_infix (hS_eq ▸ drop_take_infix _ (s₁ - j * k) (s₂ - s₁))) hS_per
  rw [List.length_take, List.length_drop] at hle; omega

/-- Every periodic factor `U` of `(clipFactorMorph v).expand w` of length `2 * p + 5 ≤ U.length`
contains a five-letter boundary marker. -/
lemma exists_marker_in_long_periodic {v : List Bool} (hv_ovf : List.IsOverlapFreeWord v)
    (hp : [false, true, true, false] <+: v ∨ [true, false, false, true] <+: v)
    (hs : [false, false, true, false] <:+ v ∨ [true, true, false, true] <:+ v)
    {w pref U suff : List Bool} (hfull : pref ++ U ++ suff = (clipFactorMorph v).expand w)
    {p : ℕ} (hper : List.HasBoundedPeriod U p) (h2p : 2 * p + 5 ≤ U.length) :
    ∃ (i : ℕ) (M : List Bool), i + 5 ≤ U.length ∧ isMarker M = true ∧ (U.drop i).take 5 = M := by
  have hk5 : 5 ≤ v.length := by
    rcases hp with hp | hp <;> rcases hs with hs | hs <;>
      exact five_le_length_of_disjoint_four hp hs (by decide) (by decide) (by decide)
  set k := v.length; have hk1 : 1 ≤ k := by omega
  have hunif : IsUniformMorphism k (clipFactorMorph v) := isUniformMorphism_clipFactorMorph v
  have hlen : pref.length + U.length + suff.length = w.length * k :=
    length_append_expand_of_isUniform hunif hfull
  have hvc_ovf := isOverlapFreeWord_bitCompl hv_ovf
  have hblk_ovf : ∀ j (hj : j < w.length),
      List.IsOverlapFreeWord ((clipFactorMorph v).mapLetter (w[j]'hj)) := fun j hj ↦ by
    cases w[j]'hj <;> [exact hv_ovf; exact hvc_ovf]
  set x₀ := pref.length; set x₁ := pref.length + U.length
  set a₀ := x₀ / k; set b₁ := (x₁ + k - 1) / k
  obtain ⟨ha0_mul, hx0_lt, hx1_le, _, hb1_lt', hb1_le_w, ha0_b1⟩ :=
    block_cover_bounds hk1 (by dsimp only [x₀, x₁]; omega : x₀ < x₁)
      (by dsimp only [x₁]; omega : x₁ ≤ w.length * k)
  change a₀ * k ≤ x₀ at ha0_mul
  change x₀ < (a₀ + 1) * k at hx0_lt
  change x₁ ≤ b₁ * k at hx1_le
  change (b₁ - 1) * k < x₁ at hb1_lt'
  change b₁ ≤ w.length at hb1_le_w
  change a₀ < b₁ at ha0_b1
  have ha1k : (a₀ + 1) * k = a₀ * k + k := by ring
  have ha2k : (a₀ + 2) * k = a₀ * k + 2 * k := by ring
  have ha12 : (a₀ + 2) * k = (a₀ + 1) * k + k := by ring
  have ha3k : (a₀ + 3) * k = (a₀ + 2) * k + k := by ring
  have hU_eq : U.length = x₁ - x₀ := by dsimp only [x₀, x₁]; omega
  have hbound : ∃ q : ℕ, 1 ≤ q ∧ q < w.length ∧ x₀ + 4 ≤ q * k ∧ q * k + 2 ≤ x₁ := by
    by_cases hb1 : b₁ = a₀ + 1
    · have hle := slice_length_le_two_mul_of_in_block hunif hblk_ovf hfull hper
        (j := a₀) (s₁ := x₀) (s₂ := x₁)
        (by omega) le_rfl (by omega) le_rfl ha0_mul (hb1 ▸ hx1_le)
      omega
    · by_cases hb2 : b₁ = a₀ + 2
      · have hq_gt : (a₀ + 1) * k < x₁ := by rw [← show b₁ - 1 = a₀ + 1 by omega]; exact hb1_lt'
        have hl := slice_length_le_two_mul_of_in_block hunif hblk_ovf hfull hper
          (j := a₀) (s₁ := x₀) (s₂ := (a₀ + 1) * k)
          (by omega) le_rfl (by omega) (by omega) ha0_mul le_rfl
        have hr := slice_length_le_two_mul_of_in_block hunif hblk_ovf hfull hper
          (j := a₀ + 1) (s₁ := (a₀ + 1) * k) (s₂ := x₁)
          (by omega) (by omega) (by omega) le_rfl (by omega) (hb2 ▸ hx1_le)
        have hq_pos : 1 ≤ a₀ + 1 := Nat.le_add_left 1 a₀
        have hq_w : a₀ + 1 < w.length := by rw [hb2] at hb1_le_w; omega
        have hlo : x₀ + 4 ≤ (a₀ + 1) * k := by omega
        have hhi : (a₀ + 1) * k + 2 ≤ x₁ := by omega
        exact ⟨a₀ + 1, hq_pos, hq_w, hlo, hhi⟩
      · by_cases hb3 : b₁ = a₀ + 3
        · have hq_gt : (a₀ + 2) * k < x₁ := by
            rw [← show b₁ - 1 = a₀ + 2 by omega]; exact hb1_lt'
          have hk_le : k ≤ 2 * p := by
            have h := slice_length_le_two_mul_of_in_block hunif hblk_ovf hfull hper
              (j := a₀ + 1) (s₁ := (a₀ + 1) * k) (s₂ := (a₀ + 2) * k)
              (by omega) (by omega) (by omega) (by omega) le_rfl le_rfl
            omega
          by_cases hr2 : (a₀ + 2) * k + 2 ≤ x₁
          · have hq_pos : 1 ≤ a₀ + 2 := Nat.le_add_left 1 (a₀ + 1)
            have hq_w : a₀ + 2 < w.length := by rw [hb3] at hb1_le_w; omega
            have hlo : x₀ + 4 ≤ (a₀ + 2) * k := by omega
            exact ⟨a₀ + 2, hq_pos, hq_w, hlo, hr2⟩
          · have hq_pos : 1 ≤ a₀ + 1 := Nat.le_add_left 1 a₀
            have hq_w : a₀ + 1 < w.length := by rw [hb3] at hb1_le_w; omega
            have hx1_bd : x₁ ≤ b₁ * k := hx1_le
            rw [hb3] at hx1_bd
            have hlo : x₀ + 4 ≤ (a₀ + 1) * k := by omega
            have hhi : (a₀ + 1) * k + 2 ≤ x₁ := by omega
            exact ⟨a₀ + 1, hq_pos, hq_w, hlo, hhi⟩
        · have hb1_ge4 : a₀ + 4 ≤ b₁ := by omega
          have h3lt : (a₀ + 3) * k < x₁ :=
            lt_of_le_of_lt (Nat.mul_le_mul_right k (by omega : a₀ + 3 ≤ b₁ - 1)) hb1_lt'
          have hq_pos : 1 ≤ a₀ + 2 := Nat.le_add_left 1 (a₀ + 1)
          have hq_w : a₀ + 2 < w.length := by omega
          have hlo : x₀ + 4 ≤ (a₀ + 2) * k := by omega
          have hhi : (a₀ + 2) * k + 2 ≤ x₁ := by omega
          exact ⟨a₀ + 2, hq_pos, hq_w, hlo, hhi⟩
  rcases hbound with ⟨q, hq1, hqw, hq_lo, hq_hi⟩
  set s4 := ((clipFactorMorph v).mapLetter (w[q - 1]'(by omega))).drop (k - 4)
  set t4 := ((clipFactorMorph v).mapLetter (w[q]'hqw)).take 4
  obtain ⟨off, hoff, hM⟩ := exists_marker_at_boundary
    (mapLetter_drop_four_eq (by omega) hs (w[q - 1]'(by omega)))
    (mapLetter_take_four_eq hp (w[q]'hqw))
  set i := q * k - x₀ - 4 + off
  refine ⟨i, ((U.drop i).take 5), by omega, ?_, rfl⟩
  have hs4_len0 : s4.length = 4 := by simp only [s4, List.length_drop, hunif _]; omega
  have ht4_len0 : t4.length = 4 := by simp only [t4, List.length_take, hunif _]; omega
  have hs4_len : (s4.drop off).length = 4 - off := by simp [hs4_len0]
  have h8 := drop_take_expand_boundary hunif w hq1 hqw (by omega)
  have hdrop_s4 : (s4 ++ t4).drop off = s4.drop off ++ t4 :=
    List.drop_append_of_le_length (by omega)
  have hdrop_s4_2 : (s4 ++ t4.take 2).drop off = s4.drop off ++ t4.take 2 :=
    List.drop_append_of_le_length (by omega)
  have htake_eq : (U.drop i).take 5 = ((s4 ++ t4.take 2).drop off).take 5 := by
    rw [drop_take_infix_eq hfull (by omega : i + 5 ≤ U.length),
      show x₀ + i = (q * k - 4) + off by omega,
      ← (by rw [List.drop_take, List.drop_drop, List.take_take,
        Nat.min_eq_left (by omega : 5 ≤ 8 - off)] :
        ((((clipFactorMorph v).expand w).drop (q * k - 4)).take 8 |>.drop off).take 5 =
          (((clipFactorMorph v).expand w).drop (q * k - 4 + off)).take 5),
      h8]
    change ((s4 ++ t4).drop off).take 5 = ((s4 ++ t4.take 2).drop off).take 5
    rw [hdrop_s4, hdrop_s4_2, List.take_append, List.take_append, hs4_len]
    congr 1
    dsimp only [t4]
    simp only [List.take_take]
    rw [Nat.min_eq_left (by omega : 2 ≤ 4), Nat.min_eq_left (by omega : 5 - (4 - off) ≤ 2),
      Nat.min_eq_left (by omega : 5 - (4 - off) ≤ 4)]
  rwa [htake_eq]

end MarkersAndViolations

/-! ### 2. Lemma `l:cubefree` and the `(3 - 1 / k)⁺`-Free Strengthening -/

section LemmaCubefree

private theorem isExtPowerFree_clipFactorMorph_shape_a {v : List Bool}
    (hv_ovf : List.IsOverlapFreeWord v)
    (hno0 : ¬ ([false, false, true, false, false] <:+: v))
    (hno1 : ¬ ([true, true, false, true, true] <:+: v))
    (hp : [false, true, true, false] <+: v)
    (hs : [false, false, true, false] <:+ v ∨ [true, true, false, true] <:+ v)
    {α : ExtReal} (hα : ExtReal.plus (3 - 1 / (v.length : ℝ)) ≤ α) :
    IsExtPowerFreeMorphism α (clipFactorMorph v) := by
  have hk5 : 5 ≤ v.length :=
    hs.elim (fun h ↦ five_le_length_of_disjoint_four hp h (by decide) (by decide) (by decide))
      (fun h ↦ five_le_length_of_disjoint_four hp h (by decide) (by decide) (by decide))
  set k := v.length; have hk1 : 1 ≤ k := by omega
  have hunif := isUniformMorphism_clipFactorMorph v
  intro w hw; by_contra hnot
  obtain ⟨U, p, hU_inf, hp_per, hviol⟩ := exists_violates_of_not_isExtPowerFreeWord hnot
  have hlt_ratio : 3 - 1 / (k : ℝ) < (U.length : ℝ) / (p : ℝ) := by
    cases α <;> [exact lt_of_lt_of_le (ExtReal.plus_le_ofReal.mp hα) hviol;
      exact lt_of_le_of_lt (ExtReal.plus_le_plus.mp hα) hviol]
  have hp_pos : 0 < p := hp_per.pos
  have hk_real : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hp_real : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hmul_nat : (3 * k - 1) * p < k * U.length := by
    have h1 : (3 * (k : ℝ) - 1) / (k : ℝ) < (U.length : ℝ) / (p : ℝ) := by
      have : (3 : ℝ) - 1 / (k : ℝ) = (3 * (k : ℝ) - 1) / (k : ℝ) := by field_simp [hk_real.ne']
      linarith
    rw [div_lt_div_iff₀ hk_real hp_real] at h1
    have hcast : ((3 * k - 1 : ℕ) : ℝ) = 3 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [← hcast] at h1; exact_mod_cast (by linarith : ((3 * k - 1 : ℕ) : ℝ) * p < k * U.length)
  by_cases hp4 : p ≤ 4
  · have h3p : 3 * p ≤ U.length := by
      have : (3 * p - 1) * k ≤ (3 * k - 1) * p := by
        zify [show 1 ≤ 3 * p by omega, show 1 ≤ 3 * k by omega]; nlinarith
      have hlt_k : k * (3 * p - 1) < k * U.length := by rw [Nat.mul_comm]; omega
      have := (Nat.mul_lt_mul_left hk1).mp hlt_k; omega
    let X := U.take p; have hX_len : X.length = p := List.length_take_of_le (by omega)
    have htake3p : U.take (3 * p) = X ++ X ++ X := by
      refine List.HasBoundedPeriod.eq_of_take_eq (hp_per.take (by omega : p ≤ 3 * p))
        (hX_len ▸ hasBoundedPeriod_cube (hX_len ▸ hp_pos))
        (by simp [List.length_take, hX_len]; omega) ?_
      rw [List.take_take, Nat.min_eq_left (by omega : p ≤ 3 * p), List.append_assoc]
      conv_rhs => rw [← hX_len, List.take_left]
    exact not_cube_le_four_clipFactorMorph_shape_a hv_ovf hp hs (hX_len ▸ hp_pos)
      (hX_len ▸ hp4) ((htake3p ▸ (List.take_prefix (3 * p) U).isInfix).trans hU_inf)
  · have hp5 : 5 ≤ p := by omega
    by_cases hdvd : k ∣ p
    · rcases hdvd with ⟨c, hc_eq⟩; have hp_eq : p = c * k := by rw [hc_eq, Nat.mul_comm]
      subst hp_eq; have hc1 : 1 ≤ c := by by_contra hc0; simp [show c = 0 by omega] at hp_pos
      have h2p : 2 * (c * k) < U.length := by
        have hlt_k : k * (2 * (c * k)) < k * U.length :=
          calc k * (2 * (c * k)) < (2 * (c * k) + 1) * k := by
                rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm k _]; omega
            _ ≤ (3 * k - 1) * (c * k) := by zify [show 1 ≤ 3 * k by omega]; nlinarith
            _ < k * U.length := hmul_nat
        exact (Nat.mul_lt_mul_left hk1).mp hlt_k
      rcases hU_inf with ⟨pref, suff, hfull⟩
      have hhead : ∀ a b : Bool,
          ((clipFactorMorph v).mapLetter a)[0]'(by rw [hunif]; exact hk1) =
            ((clipFactorMorph v).mapLetter b)[0]'(by rw [hunif]; exact hk1) → a = b := by
        intro a b heq; have h0_eq : v[0]'(by omega) = false := by obtain ⟨r, hr⟩ := hp; simp [← hr]
        cases a <;> cases b <;> first | rfl | (simp [List.bitCompl_def, h0_eq] at heq)
      have hlast : ∀ a b : Bool,
          ((clipFactorMorph v).mapLetter a)[k - 1]'(by
            rw [hunif]; exact Nat.sub_lt hk1 Nat.one_pos) =
          ((clipFactorMorph v).mapLetter b)[k - 1]'(by
            rw [hunif]; exact Nat.sub_lt hk1 Nat.one_pos) → a = b := by
        intro a b heq
        cases hx : v[k - 1]'(by omega) <;> cases a <;> cases b <;>
          first | rfl | (simp [List.bitCompl_def, hx] at heq)
      obtain ⟨u, hu_inf, hu_per, hlen_le⟩ :=
        dvd_period_reduction_sync hk1 (clipFactorMorph v) hunif hhead hlast hfull hc1 hp_per h2p
      exact not_violates_of_isExtPowerFreeWord hw hu_inf hu_per (hviol.mono_ratio hp_pos hc1 (by
        have := Nat.mul_le_mul_right c hlen_le
        simpa only [Nat.mul_assoc, Nat.mul_comm k (u.length * c), Nat.mul_comm c k] using this))
    · have h2p5 : 2 * p + 5 ≤ U.length := by
        by_cases hpk : p ≤ k
        · have hpk' : p < k := by by_contra hge; exact hdvd ((by omega : p = k) ▸ dvd_refl k)
          have hlt_k : k * (3 * p - 1) < k * U.length := by
            have : (3 * p - 1) * k ≤ (3 * k - 1) * p := by
              zify [show 1 ≤ 3 * p by omega, show 1 ≤ 3 * k by omega]; nlinarith
            rw [Nat.mul_comm]; omega
          have := (Nat.mul_lt_mul_left hk1).mp hlt_k; omega
        · have hlt_k : k * (2 * p + 4) < k * U.length := by
            have : (2 * p + 4) * k ≤ (3 * k - 1) * p := by
              zify [show 1 ≤ 3 * k by omega]; nlinarith
            rw [Nat.mul_comm]; omega
          have := (Nat.mul_lt_mul_left hk1).mp hlt_k; omega
      rcases hU_inf with ⟨pref, suff, hfull⟩
      obtain ⟨i, M, hi5, hM, hMi⟩ :=
        exists_marker_in_long_periodic hv_ovf (Or.inl hp) hs hfull hp_per h2p5
      have hlen_W :
          pref.length + U.length + suff.length = ((clipFactorMorph v).expand w).length := by
        simpa [List.length_append, Nat.add_assoc] using congrArg List.length hfull
      have hM_shift : ∀ {j : ℕ} (hj : j + 5 ≤ U.length),
          (∀ t (ht : t < 5), U[j + t]'(by omega) = U[i + t]'(by omega)) →
            (pref.length + j + markerShift M) % k = 0 := by
        intro j hj hget
        have hMj : (U.drop j).take 5 = M := by
          rw [← hMi]; refine List.ext_getElem (by simp; omega) fun t ht₁ _ ↦ ?_
          have ht5 : t < 5 := by simp only [List.length_take] at ht₁; omega
          simp only [List.getElem_take, List.getElem_drop]; exact hget t ht5
        exact marker_pos_mod_eq hv_ovf hno0 hno1 (Or.inl hp) hs hM (by omega)
          ((drop_take_infix_eq hfull hj).symm.trans hMj)
      have hs1 := hM_shift hi5 fun _ _ ↦ rfl
      have hs2 : ∃ s₂ : ℕ, (s₂ + markerShift M) % k = 0 ∧
          (s₂ + p = pref.length + i ∨ pref.length + i + p = s₂) := by
        by_cases hpi : p ≤ i
        · exact ⟨pref.length + (i - p), hM_shift (by omega) fun t ht ↦ by
            simpa [show i - p + t + p = i + t by omega] using
              hp_per.getElem_eq_add (i := i - p + t) (by omega), Or.inl (by omega)⟩
        · exact ⟨pref.length + (i + p), hM_shift (by omega) fun t ht ↦ by
            simpa [show i + t + p = i + p + t by omega] using
              (hp_per.getElem_eq_add (i := i + t) (by omega)).symm, Or.inr (by omega)⟩
      rcases hs2 with ⟨s₂, hs2_mod, hrel⟩
      have hd1 : k ∣ pref.length + i + markerShift M := Nat.dvd_of_mod_eq_zero hs1
      have hd2 : k ∣ s₂ + markerShift M := Nat.dvd_of_mod_eq_zero hs2_mod
      rcases hrel with hrel | hrel
      · exact hdvd ((Nat.dvd_add_right hd2).mp (by
          rw [show pref.length + i + markerShift M = (s₂ + markerShift M) + p by omega] at hd1
          exact hd1))
      · exact hdvd ((Nat.dvd_add_right hd1).mp (by
          rw [show s₂ + markerShift M = (pref.length + i + markerShift M) + p by omega] at hd2
          exact hd2))

/-- Overlap-free generalization of Lemma `l:cubefree`: any overlap-free binary word `v` avoiding
`00100` and `11011` and satisfying `HasClippedCubefreeShape v` induces a `(3 - 1 / |v|)⁺`-free
(and hence `α`-free for all `α ≥ (3 - 1 / |v|)⁺`) complementary morphism `clipFactorMorph v`. -/
theorem isExtPowerFree_clipFactorMorph_of_overlapFree {v : List Bool}
    (hv_ovf : List.IsOverlapFreeWord v)
    (hno0 : ¬ ([false, false, true, false, false] <:+: v))
    (hno1 : ¬ ([true, true, false, true, true] <:+: v))
    (hshape : HasClippedCubefreeShape v)
    {α : ExtReal} (hα : ExtReal.plus (3 - 1 / (v.length : ℝ)) ≤ α) :
    IsExtPowerFreeMorphism α (clipFactorMorph v) := by
  have hshape_a : ∀ {u : List Bool}, List.IsOverlapFreeWord u →
      ¬ ([false, false, true, false, false] <:+: u) →
      ¬ ([true, true, false, true, true] <:+: u) →
      ([false, true, true, false] <+: u ∨ [true, false, false, true] <+: u) →
      ([false, false, true, false] <:+ u ∨ [true, true, false, true] <:+ u) →
      ExtReal.plus (3 - 1 / (u.length : ℝ)) ≤ α →
      IsExtPowerFreeMorphism α (clipFactorMorph u) := by
    intro u hu h0 h1 hp hs hαu
    rcases hp with hp | hp
    · exact isExtPowerFree_clipFactorMorph_shape_a hu h0 h1 hp hs hαu
    · have huc_free := isExtPowerFree_clipFactorMorph_shape_a (isOverlapFreeWord_bitCompl hu)
        (fun h ↦ h1 (by
          simpa [List.bitCompl_def, List.map_map, Function.comp_def, Bool.not_not]
            using h.map (!·)))
        (fun h ↦ h0 (by
          simpa [List.bitCompl_def, List.map_map, Function.comp_def, Bool.not_not]
            using h.map (!·)))
        (by simpa [List.bitCompl_def] using hp.map (!·))
        (hs.elim (fun h ↦ Or.inr (by simpa [List.bitCompl_def] using h.map (!·)))
          (fun h ↦ Or.inl (by simpa [List.bitCompl_def] using h.map (!·))))
        (by simpa [List.length_bitCompl] using hαu)
      rwa [clipFactorMorph_bitCompl, isExtPowerFreeMorphism_comp_thetaMorph_iff] at huc_free
  rw [hasClippedCubefreeShape_iff] at hshape
  rcases hshape with ⟨hp, hs⟩ | ⟨hp, hs⟩
  · exact hshape_a hv_ovf hno0 hno1 hp hs hα
  · have hrev_free := hshape_a (isOverlapFreeWord_reverse hv_ovf)
      (fun h ↦ hno0 (by simpa using List.reverse_infix.mpr h))
      (fun h ↦ hno1 (by simpa using List.reverse_infix.mpr h))
      (hs.elim (fun h ↦ Or.inl (by simpa [List.reverse_prefix] using List.reverse_prefix.mpr h))
        (fun h ↦ Or.inr (by simpa [List.reverse_prefix] using List.reverse_prefix.mpr h)))
      (hp.elim (fun h ↦ Or.inl (by simpa [List.reverse_suffix] using List.reverse_suffix.mpr h))
        (fun h ↦ Or.inr (by simpa [List.reverse_suffix] using List.reverse_suffix.mpr h)))
      (by simpa [List.length_reverse] using hα)
    rwa [clipFactorMorph_reverse, isExtPowerFreeMorphism_reverse_iff] at hrev_free

private lemma not_isFactorOfInf_a_a_na_a_a_thueMorse (a : Bool) :
    ¬ List.IsFactorOfInf [a, a, !a, a, a] TauCeti.thueMorse := by
  intro h; obtain ⟨s, hs⟩ := List.isFactorOfInf_iff.mp h
  have hget : ∀ j (hj : j < 5), TauCeti.thueMorse (s + j) = [a, a, !a, a, a][j]'hj := fun j hj ↦ by
    have hq := congrArg (·[j]?) hs
    rw [List.getElem?_infSlice, List.getElem?_eq_getElem (by simp; omega),
      ite_eq_left_iff.mpr (by intro hlt; exfalso; apply hlt; simp; omega)] at hq
    exact Option.some.inj hq
  have h01 : TauCeti.thueMorse s = TauCeti.thueMorse (s + 1) := by
    simpa using (hget 0 (by omega)).trans (hget 1 (by omega)).symm
  have h34 : TauCeti.thueMorse (s + 3) = TauCeti.thueMorse (s + 4) := by
    simpa using (hget 3 (by omega)).trans (hget 4 (by omega)).symm
  rcases Nat.even_or_odd s with hev | ⟨m, rfl⟩
  · exact ThueMorse.thueMorse_ne_succ_of_even hev h01
  · have hev2 : Even (2 * m + 1 + 3) := ⟨m + 2, by omega⟩
    exact ThueMorse.thueMorse_ne_succ_of_even hev2 (by simpa [Nat.add_assoc] using h34)

/-- Unified Lemma `l:cubefree` and `(3 - 1 / |v|)⁺`-free strengthening for `α ≥ (3 - 1 / |v|)⁺`. -/
theorem isExtPowerFree_clipFactorMorph_of_le {v : List Bool}
    (hv : List.IsFactorOfInf v TauCeti.thueMorse) (hshape : HasClippedCubefreeShape v)
    {α : ExtReal} (hα : ExtReal.plus (3 - 1 / (v.length : ℝ)) ≤ α) :
    IsExtPowerFreeMorphism α (clipFactorMorph v) :=
  isExtPowerFree_clipFactorMorph_of_overlapFree (isOverlapFreeWord_of_isFactorOfInf_thueMorse hv)
    (fun h ↦ not_isFactorOfInf_a_a_na_a_a_thueMorse false (hv.of_infix h))
    (fun h ↦ not_isFactorOfInf_a_a_na_a_a_thueMorse true (hv.of_infix h)) hshape hα

/-- Section 2.3 strengthening of Lemma `l:cubefree`: if `v` is a factor of `TauCeti.thueMorse`
satisfying `HasClippedCubefreeShape v`, then `clipFactorMorph v` is `(3 - 1 / |v|)⁺`-free. -/
theorem isAlmostThreeFree_clipFactorMorph {v : List Bool}
    (hv : List.IsFactorOfInf v TauCeti.thueMorse) (hshape : HasClippedCubefreeShape v) :
    IsExtPowerFreeMorphism (ExtReal.plus (3 - 1 / (v.length : ℝ))) (clipFactorMorph v) :=
  isExtPowerFree_clipFactorMorph_of_le hv hshape le_rfl

/-- Lemma `l:cubefree`: if `v` is a factor of `TauCeti.thueMorse` satisfying
`HasClippedCubefreeShape v`, then `clipFactorMorph v` is cubefree (`3`-free). -/
theorem isCubefree_clipFactorMorph {v : List Bool}
    (hv : List.IsFactorOfInf v TauCeti.thueMorse) (hshape : HasClippedCubefreeShape v) :
    IsExtPowerFreeMorphism (ExtReal.ofReal 3) (clipFactorMorph v) := by
  have hk5 : 5 ≤ v.length := hshape.five_le_length
  have hk_pos : (0 : ℝ) < (v.length : ℝ) := by exact_mod_cast (by omega : 0 < v.length)
  exact isExtPowerFree_clipFactorMorph_of_le hv hshape
    (ExtReal.plus_le_ofReal.mpr (by linarith [one_div_pos.mpr hk_pos]))

end LemmaCubefree

/-! ### 3. Lemma `l:notcubefree`: Forbidden Prefix/Suffix Patterns -/

section LemmaNotCubefree

/-- `[false, false]` is cubefree. -/
lemma cubefree_ff : IsExtPowerFreeWord (ExtReal.ofReal 3) [false, false] :=
  isCubefreeWord_of_hasCubeRangeBool_false (by decide)

/-- `[false, true]` is cubefree. -/
lemma cubefree_ft : IsExtPowerFreeWord (ExtReal.ofReal 3) [false, true] :=
  isCubefreeWord_of_hasCubeRangeBool_false (by decide)

/-- `[true, false]` is cubefree. -/
lemma cubefree_tf : IsExtPowerFreeWord (ExtReal.ofReal 3) [true, false] :=
  isCubefreeWord_of_hasCubeRangeBool_false (by decide)

private lemma not_cubefree_clipFactorMorph_of_glue {v Z : List Bool} (hZ : Z ≠ [])
    (hpre : Z ++ Z <+: v) (hsuf : Z <:+ v ∨ Z <:+ v.bitCompl) :
    ¬ IsExtPowerFreeMorphism (ExtReal.ofReal 3) (clipFactorMorph v) := by
  rcases hpre with ⟨r, hr⟩; intro hfree
  rcases hsuf with ⟨l, hl⟩ | ⟨l, hl⟩
  · have hc : Z ++ Z ++ Z <:+: (clipFactorMorph v).expand [false, false] := ⟨l, r, by
      simp only [WordMorphism.expand_cons, WordMorphism.expand_nil, clipFactorMorph_false,
        List.append_nil]
      calc l ++ (Z ++ Z ++ Z) ++ r = (l ++ Z) ++ ((Z ++ Z) ++ r) := by simp [List.append_assoc]
        _ = v ++ v := by rw [hl, hr]⟩
    exact (isExtPowerFreeWord_three_iff.mp (hfree [false, false] cubefree_ff)) Z hZ hc
  · have hc : Z ++ Z ++ Z <:+: (clipFactorMorph v).expand [true, false] := ⟨l, r, by
      simp only [WordMorphism.expand_cons, WordMorphism.expand_nil, clipFactorMorph_true,
        clipFactorMorph_false, List.append_nil]
      calc l ++ (Z ++ Z ++ Z) ++ r = (l ++ Z) ++ ((Z ++ Z) ++ r) := by simp [List.append_assoc]
        _ = v.bitCompl ++ v := by rw [hl, hr]⟩
    exact (isExtPowerFreeWord_three_iff.mp (hfree [true, false] cubefree_tf)) Z hZ hc

private lemma not_cubefree_of_prefix_aa {v : List Bool} {a : Bool} (hp : [a, a] <+: v) :
    ¬ IsExtPowerFreeMorphism (ExtReal.ofReal 3) (clipFactorMorph v) := by
  have h2 : 2 ≤ v.length := by have := hp.length_le; simpa using this
  have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
  set b := v.getLast hv_ne
  have hv_last : v.dropLast ++ [b] = v := List.dropLast_append_getLast hv_ne
  refine not_cubefree_clipFactorMorph_of_glue (List.cons_ne_nil a []) hp ?_
  by_cases hba : b = a
  · exact Or.inl ⟨v.dropLast, by rw [← hba, hv_last]⟩
  · have hba' : b = !a := by revert hba; generalize b = b'; cases b' <;> cases a <;> decide
    exact Or.inr ⟨v.dropLast.bitCompl, by rw [← hv_last]; simp [List.bitCompl_def, hba']⟩

private lemma not_cubefree_of_suffix_aa {v : List Bool} {a : Bool} (hs : [a, a] <:+ v) :
    ¬ IsExtPowerFreeMorphism (ExtReal.ofReal 3) (clipFactorMorph v) := by
  have hp : [a, a] <+: v.reverse := by
    simpa [List.reverse_prefix] using List.reverse_prefix.mpr hs
  intro hfree; rw [← isExtPowerFreeMorphism_reverse_iff, ← clipFactorMorph_reverse] at hfree
  exact not_cubefree_of_prefix_aa hp hfree

private lemma not_cubefree_of_prefix_alt4 {v : List Bool} {a : Bool}
    (hp : [a, !a, a, !a] <+: v) :
    ¬ IsExtPowerFreeMorphism (ExtReal.ofReal 3) (clipFactorMorph v) := by
  have h4 : 4 ≤ v.length := by have := hp.length_le; simpa using this
  have hdrop_len : (v.drop (v.length - 2)).length = 2 := by simp; omega
  rcases List.length_eq_two.mp hdrop_len with ⟨x, y, hxy⟩
  have hsuf : [x, y] <:+ v := hxy ▸ List.drop_suffix _ _
  by_cases heq : x = y
  · subst heq; exact not_cubefree_of_suffix_aa hsuf
  · refine not_cubefree_clipFactorMorph_of_glue (List.cons_ne_nil a [!a]) hp ?_
    by_cases hxa : x = a
    · have hya : y = !a := by revert heq hxa; cases x <;> cases y <;> cases a <;> decide
      exact Or.inl (by rw [hxa, hya] at hsuf; exact hsuf)
    · have hxa' : x = !a := by revert hxa; cases x <;> cases a <;> decide
      have hya' : y = a := by revert heq hxa; cases x <;> cases y <;> cases a <;> decide
      obtain ⟨l, hl⟩ := (by rw [hxa', hya'] at hsuf; exact hsuf : [!a, a] <:+ v)
      exact Or.inr ⟨l.bitCompl, by rw [← hl]; simp [List.bitCompl_def, Bool.not_not]⟩

/-- Lemma `l:notcubefree`: if `v` begins or ends with `a a` or `a !a a !a` for some `a : Bool`,
then `clipFactorMorph v` is not cubefree. (This holds for all binary words `v`, and in
particular for factors of `TauCeti.thueMorse`.) -/
theorem not_isCubefree_clipFactorMorph_of_prefix_or_suffix {v : List Bool}
    (h : ∃ a : Bool, [a, a] <+: v ∨ [a, !a, a, !a] <+: v ∨
      [a, a] <:+ v ∨ [a, !a, a, !a] <:+ v) :
    ¬ IsExtPowerFreeMorphism (ExtReal.ofReal 3) (clipFactorMorph v) := by
  rcases h with ⟨a, h1 | h1 | h1 | h1⟩
  · exact not_cubefree_of_prefix_aa h1
  · exact not_cubefree_of_prefix_alt4 h1
  · exact not_cubefree_of_suffix_aa h1
  · have hp : [!a, !(!a), !a, !(!a)] <+: v.reverse := by
      simpa [Bool.not_not] using List.reverse_prefix.mpr h1
    intro hfree; rw [← isExtPowerFreeMorphism_reverse_iff, ← clipFactorMorph_reverse] at hfree
    exact not_cubefree_of_prefix_alt4 hp hfree

end LemmaNotCubefree

end Papers.arxiv_2310_15064
