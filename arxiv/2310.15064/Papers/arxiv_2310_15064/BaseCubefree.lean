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

/-!
# Cubefree Base Morphisms (`gMorph`, `rhoMorph`, `psiMorph`)

This module proves cubefreeness and `(18/7)⁺`-freeness of the fixed base morphisms used in
Sections 2.2, 2.3, and 3.3 of Shallit, Shur, and Zorcic, *Power-free complementary binary
morphisms* (`arXiv:2310.15064`), inside `namespace Papers.arxiv_2310_15064` under standard Lean
axioms:
1. `isAlmostThreeFree_gMorph` and `isCubefree_gMorph`: `gMorph` (`0 ↦ 011001001101`) is
   `(18/7)⁺`-free and cubefree (`t:comp3free`, `t:below3`).
2. `isCubefree_rhoMorph` and `isCubefree_psiMorph`: `rhoMorph` (`0 ↦ 001, 1 ↦ 011`) and
   `psiMorph` (`0 ↦ 010, 1 ↦ 011`) are cubefree (`r:3uniform`).
-/

public section

namespace Papers.arxiv_2310_15064

section BaseCubefreeMorphisms

private def hasBoundedPeriodBool (u : List Bool) (p : ℕ) : Bool :=
  decide (1 ≤ p) && decide (p ≤ u.length) && (u.take (u.length - p) == u.drop p)

private lemma hasBoundedPeriodBool_of {u : List Bool} {p : ℕ} (hp : List.HasBoundedPeriod u p) :
    hasBoundedPeriodBool u p = true := by
  rcases List.hasBoundedPeriod_iff_take_eq_drop.mp hp with ⟨h1, h2, h3⟩
  simp [hasBoundedPeriodBool, h1, h2, h3]

private def isStrictRatioFreeBool (num den : ℕ) (w : List Bool) : Bool :=
  (List.range (den * w.length / num)).all fun p' ↦
    let p := p' + 1
    let L := num * p / den + 1
    (List.range (w.length + 1 - L)).all fun i ↦ !(hasBoundedPeriodBool ((w.drop i).take L) p)

private lemma isStrictRatioFree_of_bool {num den : ℕ} (hnum : 0 < num) (hden : 0 < den)
    (hden_le : den ≤ num) {w : List Bool} (hw : isStrictRatioFreeBool num den w = true) :
    IsExtPowerFreeWord (ExtReal.plus ((num : ℝ) / (den : ℝ))) w := by
  by_contra hnot
  rw [isExtPowerFreeWord_plus_iff, List.isStrictPowerFreeWord_iff_hasBoundedPeriod] at hnot
  push Not at hnot
  obtain ⟨u, hu, p, hp, hv⟩ := hnot
  have hnp : num * p < den * u.length := by
    have hlt := (div_lt_div_iff₀ (by exact_mod_cast hden : (0 : ℝ) < den)
      (by exact_mod_cast hp.pos : (0 : ℝ) < p)).mp hv
    exact_mod_cast (by linarith : (num : ℝ) * p < den * u.length)
  have huw : u.length ≤ w.length := hu.length_le
  have hnw : num * p < den * w.length := lt_of_lt_of_le hnp (Nat.mul_le_mul_left den huw)
  have hp_hi : p ≤ den * w.length / num :=
    (Nat.le_div_iff_mul_le hnum).mpr (by rw [Nat.mul_comm]; omega)
  have hp1 : 1 ≤ p := hp.pos
  set L := num * p / den + 1
  have hLu : L ≤ u.length := by
    have h1 := Nat.div_mul_le_self (num * p) den
    have h2 : (num * p / den) * den < u.length * den := by
      rw [Nat.mul_comm den u.length] at hnp; omega
    exact Nat.succ_le_of_lt ((Nat.mul_lt_mul_right hden).mp h2)
  have hpL : p ≤ L := by
    have h1 : p * den ≤ num * p := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right p hden_le
    exact le_trans ((Nat.le_div_iff_mul_le hden).mpr h1) (Nat.le_succ _)
  rcases hu with ⟨pref, suff, hfull⟩
  have hlen : pref.length + u.length + suff.length = w.length := by
    simpa only [List.length_append] using congrArg List.length hfull
  have hi_mem : pref.length ∈ List.range (w.length + 1 - L) := by rw [List.mem_range]; omega
  have hp_mem : p - 1 ∈ List.range (den * w.length / num) := by rw [List.mem_range]; omega
  have htake : (w.drop pref.length).take L = u.take L := by
    have hd : w.drop pref.length = u ++ suff := by rw [← hfull, List.append_assoc, List.drop_left]
    rw [hd, List.take_append_of_le_length hLu]
  have hp_all := List.all_eq_true.mp hw (p - 1) hp_mem
  rw [show p - 1 + 1 = p by omega] at hp_all
  have hi_all := List.all_eq_true.mp hp_all pref.length hi_mem
  rw [htake, hasBoundedPeriodBool_of (hp.take hpL)] at hi_all
  exact absurd hi_all Bool.false_ne_true

private def wordsOfLen : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => let rest := wordsOfLen n; rest.map (false :: ·) ++ rest.map (true :: ·)

private lemma mem_wordsOfLen : ∀ (n : ℕ) (w : List Bool), w.length = n → w ∈ wordsOfLen n
  | 0, [], _ => by simp [wordsOfLen]
  | n + 1, b :: ws, hw => by
    simp only [wordsOfLen, List.mem_append, List.mem_map]
    have hws := mem_wordsOfLen n ws (by simp only [List.length_cons] at hw; omega)
    cases b <;> [left; right] <;> exact ⟨ws, hws, rfl⟩

private def noCubeLe4Bool : List Bool → Bool
  | [a, b, c] => !(a == b && b == c)
  | [a, b, c, d] => !(a == b && b == c) && !(b == c && c == d)
  | _ => true

private lemma noCubeLe4_of {w : List Bool} (hwlen : w.length ≤ 4)
    (hw : IsExtPowerFreeWord (ExtReal.ofReal 3) w) : noCubeLe4Bool w = true := by
  rw [isExtPowerFreeWord_three_iff] at hw
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | l⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · cases a <;> cases b <;> cases c <;> first
      | rfl
      | exact absurd ⟨[], [], rfl⟩ (hw [false] (by decide))
      | exact absurd ⟨[], [], rfl⟩ (hw [true] (by decide))
  · cases a <;> cases b <;> cases c <;> cases d <;> first
      | rfl
      | exact absurd ⟨[], [false], rfl⟩ (hw [false] (by decide))
      | exact absurd ⟨[], [true], rfl⟩ (hw [false] (by decide))
      | exact absurd ⟨[true], [], rfl⟩ (hw [false] (by decide))
      | exact absurd ⟨[], [false], rfl⟩ (hw [true] (by decide))
      | exact absurd ⟨[], [true], rfl⟩ (hw [true] (by decide))
      | exact absurd ⟨[false], [], rfl⟩ (hw [true] (by decide))
  · simp only [List.length_cons] at hwlen; omega

private lemma gMorph_hasNoShiftedBlock : HasNoShiftedBlock 12 gMorph := by
  have hdec : (List.range 11).all (fun r' ↦ [false, true].all fun a ↦ [false, true].all fun b₁ ↦
      [false, true].all fun b₂ ↦ decide (gMorph.mapLetter a ≠
        (gMorph.mapLetter b₁).drop (r' + 1) ++ (gMorph.mapLetter b₂).take (r' + 1))) = true := by
    decide
  rw [hasNoShiftedBlock_def]
  intro a b₁ b₂ r hr0 hrk
  have h1 := List.all_eq_true.mp hdec (r - 1) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 a (by cases a <;> simp)
  have h3 := List.all_eq_true.mp h2 b₁ (by cases b₁ <;> simp)
  simpa [show r - 1 + 1 = r by omega] using
    of_decide_eq_true (List.all_eq_true.mp h3 b₂ (by cases b₂ <;> simp))

private lemma gMorph_small (x : List Bool) (hxlen : x.length ≤ 4)
    (hx : IsExtPowerFreeWord (ExtReal.ofReal 3) x) :
    IsExtPowerFreeWord (ExtReal.plus ((18 : ℝ) / 7)) (gMorph.expand x) := by
  have hdec : ((List.range 5).flatMap wordsOfLen).all (fun w ↦
      !(noCubeLe4Bool w) || isStrictRatioFreeBool 18 7 (gMorph.expand w)) = true := by decide
  have hxmem : x ∈ (List.range 5).flatMap wordsOfLen :=
    List.mem_flatMap.mpr ⟨x.length, List.mem_range.mpr (by omega), mem_wordsOfLen _ x rfl⟩
  have h1 := List.all_eq_true.mp hdec x hxmem
  simp only [Bool.or_eq_true, Bool.not_eq_true', noCubeLe4_of hxlen hx, Bool.true_eq_false,
    false_or] at h1
  simpa using isStrictRatioFree_of_bool (by omega : 0 < 18) (by omega : 0 < 7) (by omega : 7 ≤ 18)
    h1

/-- `gMorph` (`0 ↦ 011001001101, 1 ↦ 100110110010`) is `(18/7)⁺`-free (`< 3`-free). -/
theorem isAlmostThreeFree_gMorph :
    IsExtPowerFreeMorphism (ExtReal.plus ((18 : ℝ) / 7)) gMorph := by
  have hα : ExtReal.ofReal 2 < ExtReal.plus ((18 : ℝ) / 7) := by
    rw [ExtReal.ofReal_lt_plus_iff]; norm_num
  have hle3 : ExtReal.plus ((18 : ℝ) / 7) ≤ ExtReal.ofReal 3 := by
    rw [ExtReal.plus_le_ofReal]; norm_num
  refine extPowerFree_of_hasNoShiftedBlock hα (by decide) gMorph isUniformMorphism_gMorph
    (fun a b hab ↦ by cases a <;> cases b <;> first | exact absurd rfl hab | decide)
    (fun a b hab ↦ by cases a <;> cases b <;> first | exact absurd rfl hab | decide)
    gMorph_hasNoShiftedBlock fun x hxlen hxfree ↦ ?_
  have hxlen4 : x.length ≤ 4 := by
    simp only [ExtReal.ceil_plus] at hxlen
    have hceil : (⌈(18 : ℝ) / 7⌉ : ℤ) = 3 := by norm_num
    rw [hceil] at hxlen; exact_mod_cast hxlen
  exact gMorph_small x hxlen4 (hxfree.mono hle3)

/-- `gMorph` in Theorem `t:comp3free` is cubefree (`3`-free). -/
theorem isCubefree_gMorph : IsExtPowerFreeMorphism (ExtReal.ofReal 3) gMorph := by
  have hle3 : ExtReal.plus ((18 : ℝ) / 7) ≤ ExtReal.ofReal 3 := by
    rw [ExtReal.plus_le_ofReal]; norm_num
  refine extPowerFree_of_hasNoShiftedBlock (by simp only [ExtReal.ofReal_lt_ofReal]; norm_num)
    (by decide) gMorph isUniformMorphism_gMorph
    (fun a b hab ↦ by cases a <;> cases b <;> first | exact absurd rfl hab | decide)
    (fun a b hab ↦ by cases a <;> cases b <;> first | exact absurd rfl hab | decide)
    gMorph_hasNoShiftedBlock fun x hxlen hxfree ↦ ?_
  have hxlen4 : x.length ≤ 4 := by
    simp only [ExtReal.ceil_ofReal] at hxlen
    have hceil : (⌈(3 : ℝ)⌉ : ℤ) = 3 := by norm_num
    rw [hceil] at hxlen; exact_mod_cast hxlen
  exact (gMorph_small x hxlen4 hxfree).mono hle3

private lemma exists_mod_three (a b c : ℕ) (hb : b % 3 ≠ 0) (hc : c < 3) :
    ∃ t : ℕ, t < 3 ∧ (a + t * b) % 3 = c := by
  rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with ha | ha | ha <;>
    rcases (by omega : b % 3 = 1 ∨ b % 3 = 2) with hb1 | hb1 <;>
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
    first | exact ⟨0, by omega, by omega⟩ | exact ⟨1, by omega, by omega⟩ |
      exact ⟨2, by omega, by omega⟩

private lemma getElem_infix_eq_local {β : Type*} {pref U suff W : List β}
    (hfull : pref ++ U ++ suff = W) (j i : ℕ) (hj : j < U.length) (hi : i < W.length)
    (hij : i = pref.length + j) : U[j]'hj = W[i]'hi := by
  simp only [← hfull, hij, List.append_assoc,
    List.getElem_append_right (by omega : pref.length ≤ pref.length + j), Nat.add_sub_cancel_left]
  rw [List.getElem_append_left hj]

private lemma expand_eq_subst_local {β : Type*} (h : WordMorphism β) (w : List β) :
    h.expand w = List.subst h.mapLetter w := by rw [WordMorphism.expand_def, List.subst_def]

private lemma isCubefree_of_threeUniform_columns {h : WordMorphism Bool}
    (hunif : IsUniformMorphism 3 h) {c₀ c₁ c₂ : ℕ} (hc₀ : c₀ < 3) (hc₁ : c₁ < 3) (hc₂ : c₂ < 3)
    (hcol₀ : ∀ b : Bool, (h.mapLetter b)[c₀]'(by rw [hunif]; exact hc₀) = false)
    (hcol₁ : ∀ b : Bool, (h.mapLetter b)[c₁]'(by rw [hunif]; exact hc₁) = true)
    (hcol₂ : ∀ b : Bool, (h.mapLetter b)[c₂]'(by rw [hunif]; exact hc₂) = b) :
    IsExtPowerFreeMorphism (ExtReal.ofReal 3) h := by
  intro w hw; rw [isExtPowerFreeWord_three_iff]; rintro u hu ⟨pref, suff, hfull⟩
  have hu0 : 0 < u.length := List.length_pos_of_ne_nil hu
  have hW_len : (h.expand w).length = w.length * 3 := by rw [hunif.length_expand, Nat.mul_comm]
  have hlen : pref.length + 3 * u.length + suff.length = w.length * 3 := by
    have h1 := congrArg List.length hfull; simp only [List.length_append, hW_len] at h1; omega
  by_cases hdvd : 3 ∣ u.length
  · rcases hdvd with ⟨q, hq_eq⟩; have hq1 : 1 ≤ q := by omega
    set j₀ := (pref.length + 2 - c₂) / 3
    have hj0_lo : pref.length ≤ j₀ * 3 + c₂ := by
      have := Nat.lt_div_mul_add (by omega : 0 < 3) (a := pref.length + 2 - c₂); omega
    have hj0_hi : j₀ * 3 + c₂ ≤ pref.length + 2 := by
      have := Nat.div_mul_le_self (pref.length + 2 - c₂) 3; omega
    have hj0_w : j₀ + 3 * q ≤ w.length := by omega
    let v := (w.drop j₀).take (3 * q)
    have hv_len : v.length = 3 * q := by simp [v, List.length_take, List.length_drop]; omega
    have hv_per : List.HasBoundedPeriod v q := by
      rw [List.hasBoundedPeriod_iff_getElem]; refine ⟨hq1, by omega, fun j hj ↦ ?_⟩
      simp only [v, List.getElem_take, List.getElem_drop]
      have hj1 : j₀ + j < w.length := by omega
      have hj2 : j₀ + (j + q) < w.length := by omega
      have hW1 : (j₀ + j) * 3 + c₂ < (h.expand w).length := by
        rw [hW_len]; calc (j₀ + j) * 3 + c₂ < (j₀ + j + 1) * 3 := by omega
          _ ≤ w.length * 3 := Nat.mul_le_mul_right 3 hj1
      have hW2 : (j₀ + (j + q)) * 3 + c₂ < (h.expand w).length := by
        rw [hW_len]; calc (j₀ + (j + q)) * 3 + c₂ < (j₀ + (j + q) + 1) * 3 := by omega
          _ ≤ w.length * 3 := Nat.mul_le_mul_right 3 hj2
      have hU1 : (j₀ + j) * 3 + c₂ - pref.length < (u ++ u ++ u).length := by
        simp only [List.length_append]; omega
      have hU2 : (j₀ + j) * 3 + c₂ - pref.length + u.length < (u ++ u ++ u).length := by
        simp only [List.length_append]; omega
      have hper_u : List.HasBoundedPeriod (u ++ u ++ u) u.length := by
        rw [List.hasBoundedPeriod_iff_take_eq_drop]
        refine ⟨hu0, by simp, ?_⟩
        rw [show (u ++ u ++ u).length - u.length = 2 * u.length by simp; omega,
          show 2 * u.length = (u ++ u).length by simp; omega, List.take_left,
          List.append_assoc, List.drop_left]
      have heq := hper_u.getElem_eq_add hU2
      rw [getElem_infix_eq_local hfull _ _ hU1 hW1 (by omega),
        getElem_infix_eq_local hfull _ _ hU2 hW2 (by omega)] at heq
      simp only [expand_eq_subst_local] at heq
      rw [List.getElem_subst_of_isUniformSubst hunif w hj1 hc₂,
        List.getElem_subst_of_isUniformSubst hunif w hj2 hc₂, hcol₂, hcol₂] at heq
      exact heq
    have hv_inf : v <:+: w :=
      ((List.take_prefix _ _).isInfix).trans (List.drop_suffix _ _).isInfix
    rw [isExtPowerFreeWord_ofReal_iff, List.isPowerFreeWord_iff_hasBoundedPeriod] at hw
    apply hw v hv_inf q hv_per
    rw [hv_len, Nat.cast_mul, Nat.cast_ofNat,
      mul_div_cancel_right₀ _ (by exact_mod_cast (by omega : q ≠ 0))]
  · have hnd : u.length % 3 ≠ 0 := fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
    have hget : ∀ c (hc : c < 3) (val : Bool),
        (∀ b : Bool, (h.mapLetter b)[c]'(by rw [hunif]; exact hc) = val) → u[0]'hu0 = val := by
      intro c hc val hcol
      obtain ⟨t, ht, hmod⟩ := exists_mod_three pref.length u.length c hnd hc
      have hU : t * u.length < (u ++ u ++ u).length := by
        simp only [List.length_append]; nlinarith
      have hW : pref.length + t * u.length < (h.expand w).length := by rw [hW_len]; nlinarith
      have hdiv : (pref.length + t * u.length) / 3 < w.length :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith)
      have hmul : (u ++ u ++ u)[t * u.length]'hU = u[0]'hu0 := by
        rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
        · simp [List.getElem_append_left hu0]
        · simp [List.append_assoc, List.getElem_append_right le_rfl, List.getElem_append_left hu0]
        · simp only [List.getElem_append_right (by simp; omega : (u ++ u).length ≤ 2 * u.length)]
          congr 1; simp; omega
      have hdiv_eq : pref.length + t * u.length = (pref.length + t * u.length) / 3 * 3 + c := by
        rw [← hmod, Nat.mul_comm _ 3]; exact (Nat.div_add_mod _ 3).symm
      rw [← hmul, getElem_infix_eq_local hfull (t * u.length) (pref.length + t * u.length)
        hU hW rfl]
      simp only [expand_eq_subst_local]
      have hget_eq : (List.subst h.mapLetter w)[pref.length + t * u.length]'(by
          rw [← expand_eq_subst_local]; exact hW) =
          (List.subst h.mapLetter w)[(pref.length + t * u.length) / 3 * 3 + c]'(by
            rw [← hdiv_eq, ← expand_eq_subst_local]; exact hW) := by
        congr 1
      rw [hget_eq, List.getElem_subst_of_isUniformSubst hunif w hdiv hc, hcol]
    exact Bool.false_ne_true
      ((hget c₀ hc₀ false hcol₀).symm.trans (hget c₁ hc₁ true hcol₁))

/-- Remark `r:3uniform`: `rhoMorph` (`0 ↦ 001, 1 ↦ 011`) is cubefree (`3`-free). -/
theorem isCubefree_rhoMorph : IsExtPowerFreeMorphism (ExtReal.ofReal 3) rhoMorph :=
  isCubefree_of_threeUniform_columns isUniformMorphism_rhoMorph (c₀ := 0) (c₁ := 2) (c₂ := 1)
    (by omega) (by omega) (by omega)
    (fun b ↦ by cases b <;> rfl) (fun b ↦ by cases b <;> rfl) (fun b ↦ by cases b <;> rfl)

/-- Remark `r:3uniform`: `psiMorph` (`0 ↦ 010, 1 ↦ 011`) is cubefree (`3`-free). -/
theorem isCubefree_psiMorph : IsExtPowerFreeMorphism (ExtReal.ofReal 3) psiMorph :=
  isCubefree_of_threeUniform_columns isUniformMorphism_psiMorph (c₀ := 0) (c₁ := 1) (c₂ := 2)
    (by omega) (by omega) (by omega)
    (fun b ↦ by cases b <;> rfl) (fun b ↦ by cases b <;> rfl) (fun b ↦ by cases b <;> rfl)

end BaseCubefreeMorphisms

end Papers.arxiv_2310_15064
