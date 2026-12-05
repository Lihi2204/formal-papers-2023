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

public import Papers.arxiv_2310_15064.ClippedTM
public import Papers.arxiv_2310_15064.WalnutThreePlus
public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import PaperLib.Probability.MarkovChain.Unichain

/-!
# Walnut Automaton Characterization, Asymptotic Density, and Meleshko Reduction

Formalizes Sections 3.1, 3.2, and 4 of Shallit, Shur, and Zorcic (`arXiv:2310.15064`) inside
`namespace Papers.arxiv_2310_15064` under standard Lean axioms: BHMV Büchi–DFA translation and
Walnut checks (Section 3.1), Theorem `t:automaton`, Markov chain & density `1/3`, and suffix `100`
(Section 3.2, building on `WalnutThreePlus`), and the coprime Meleshko reduction (Section 4).
-/

public section

namespace Papers.arxiv_2310_15064

open PaperLib

open Filter
open scoped Topology

/-! ### 1. Section 3.1: BHMV Theorem and Walnut Warm-Up Checks -/

section WalnutBasics

/-- BHMV theorem: for `p ≥ 2` and Büchi formula `φ` in `k` free variables,
`FirstOrder.Buchi.formulaDFA p k φ` recognizes `{v | φ.Realize Empty.elim v}`, which is
`p`-recognizable and Büchi-definable in `buchiStructureNat p`. -/
theorem bhmv_formulaDFA {p : ℕ} (hp : 2 ≤ p) (k : ℕ)
    (φ : FirstOrder.Language.buchi.BoundedFormula Empty k) :
    (FirstOrder.Buchi.formulaDFA p k φ).accepts =
      Nat.buchiLanguage p {v : Fin k → ℕ |
        @FirstOrder.Language.BoundedFormula.Realize FirstOrder.Language.buchi ℕ
          (FirstOrder.Buchi.buchiStructureNat p) Empty k φ Empty.elim v} ∧
      Nat.IsPRecognizable p {v : Fin k → ℕ |
        @FirstOrder.Language.BoundedFormula.Realize FirstOrder.Language.buchi ℕ
          (FirstOrder.Buchi.buchiStructureNat p) Empty k φ Empty.elim v} ∧
      @Set.Definable ℕ ∅ FirstOrder.Language.buchi
        (FirstOrder.Buchi.buchiStructureNat p) (Fin k) {v : Fin k → ℕ |
          @FirstOrder.Language.BoundedFormula.Realize FirstOrder.Language.buchi ℕ
            (FirstOrder.Buchi.buchiStructureNat p) Empty k φ Empty.elim v} := by
  have hacc := FirstOrder.Buchi.formulaDFA_accepts hp k φ
  have hrec : Nat.IsPRecognizable p _ := ⟨_, inferInstance, _, hacc⟩
  exact ⟨hacc, hrec, (FirstOrder.Buchi.definable_buchi_iff_isPRecognizable ∅ hp _).mpr hrec⟩

/-- BHMV sentence decision procedure (`p ≥ 2`): the start state of `formulaDFA p 0 φ` accepts
iff `φ` holds in `buchiStructureNat p`. -/
theorem bhmv_sentence_iff_start_mem_accept {p : ℕ} (hp : 2 ≤ p)
    (φ : FirstOrder.Language.buchi.Sentence) :
    (FirstOrder.Buchi.formulaDFA p 0 φ).start ∈ (FirstOrder.Buchi.formulaDFA p 0 φ).accept ↔
      @FirstOrder.Language.Sentence.Realize FirstOrder.Language.buchi ℕ
        (FirstOrder.Buchi.buchiStructureNat p) φ := by
  change ([] : List (Fin 0 → Fin p)) ∈ (FirstOrder.Buchi.formulaDFA p 0 φ).accepts ↔ _
  rw [FirstOrder.Buchi.formulaDFA_accepts hp 0 φ, Nat.mem_buchiLanguage_iff, Set.mem_ofPred_eq]
  simp only [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize]
  rw [Subsingleton.elim (Nat.evalTupleWord p ([] : List (Fin 0 → Fin p)))
      (@default (Fin 0 → ℕ) Unique.instInhabited),
    Subsingleton.elim (Empty.elim : Empty → ℕ) (@default (Empty → ℕ) Unique.instInhabited)]

private def thueMorseDFA : DFA (Fin 1 → Fin 2) Bool where
  step q a := xor q (decide ((a 0).val = 1))
  start := false
  accept := {true}

/-- `{v : Fin 1 → ℕ | TauCeti.thueMorse (v 0) = true}` is `2`-recognizable and Büchi-definable.
-/
theorem isPRecognizable_thueMorse :
    Nat.IsPRecognizable 2 {v : Fin 1 → ℕ | TauCeti.thueMorse (v 0) = true} ∧
      @Set.Definable₁ ℕ ∅ FirstOrder.Language.buchi (FirstOrder.Buchi.buchiStructureNat 2)
        {n : ℕ | TauCeti.thueMorse n = true} := by
  have heval (w : List (Fin 1 → Fin 2)) (q : Bool) : thueMorseDFA.evalFrom q w =
      xor q (TauCeti.thueMorse (Nat.evalDigitsWord 2 (w.map (· 0)))) := by
    induction w generalizing q with
    | nil => simp [thueMorseDFA, Nat.evalDigitsWord_nil, TauCeti.thueMorse_zero]
    | cons a w ih =>
      rw [DFA.evalFrom_cons, ih]; change xor (xor q (decide ((a 0).val = 1))) _ = _
      rw [List.map_cons, Nat.evalDigitsWord_cons]
      have ha_lt := (a 0).isLt; interval_cases ha : (a 0).val
      · simp [TauCeti.thueMorse_two_mul]
      · rw [add_comm 1, TauCeti.thueMorse_two_mul_add_one]
        cases q <;> cases TauCeti.thueMorse (Nat.evalDigitsWord 2 (w.map (· 0))) <;> decide
  have hacc : thueMorseDFA.accepts =
      Nat.buchiLanguage 2 {v : Fin 1 → ℕ | TauCeti.thueMorse (v 0) = true} := by
    ext w; have hs : thueMorseDFA.start = false := rfl
    rw [DFA.mem_accepts, DFA.eval, hs, heval w false, Nat.mem_buchiLanguage_iff]
    change _ ↔ TauCeti.thueMorse (Nat.evalTupleWord 2 w 0) = true
    rw [Nat.evalTupleWord_def]; simp [thueMorseDFA]
  have hrec : Nat.IsPRecognizable 2 _ := ⟨Bool, inferInstance, thueMorseDFA, hacc⟩
  exact ⟨hrec, (FirstOrder.Buchi.definable₁_buchi_iff_isPRecognizable ∅ (by decide) _).mpr hrec⟩

/-- Re-export of `TauCeti.isAutomatic_thueMorse`: Thue–Morse is `2`-automatic. -/
theorem isAutomatic_thueMorse_from_tauCeti : TauCeti.IsAutomatic 2 TauCeti.thueMorse :=
  TauCeti.isAutomatic_thueMorse

private lemma take_drop_lt {β : Type*} {l : List β} {a b r : ℕ}
    (h : r < ((l.drop a).take b).length) : r < b :=
  lt_of_lt_of_le (by rwa [List.length_take] at h) (Nat.min_le_left _ _)

private lemma thueMorse_five : TauCeti.thueMorse 5 = false := by
  rw [show (5 : ℕ) = 2 ^ 2 + 1 by decide,
    TauCeti.thueMorse_two_pow_add (by decide : 1 < 2 ^ 2), TauCeti.thueMorse_one]; rfl

private lemma thueMorse_six : TauCeti.thueMorse 6 = false := by
  rw [show (6 : ℕ) = 2 * 3 by decide, TauCeti.thueMorse_two_mul, show (3 : ℕ) = 2 ^ 1 + 1 by
      decide, TauCeti.thueMorse_two_pow_add (by decide : 1 < 2 ^ 1), TauCeti.thueMorse_one]; rfl

private lemma walnut_lemma11_a_aux {i x : ℕ} (b : Bool) (hx : ∃ n : ℕ, x = 2 ^ n)
    (hmatch : ∀ t < x, xor b (TauCeti.thueMorse t) = TauCeti.thueMorse (i + t)) (hi : i ≤ x) :
    i = 0 ∨ i = x := by
  rcases hx with ⟨n, rfl⟩; rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  · have h02 : List.infPrefix TauCeti.thueMorse (2 * 2 ^ n) =
        (tmMorph.pow n).expand [false, !false] := by
      rw [infPrefix_thueMorse_mul_two_pow 2 n, List.infPrefix_succ, List.infPrefix_one,
        TauCeti.thueMorse_zero, TauCeti.thueMorse_one]; rfl
    refine block_occurrences_tm_pow_ne (a := false) (c := b) hn (by simp; omega) ?_
    rw [← h02]; refine List.ext_getElem (by simp; omega) fun r hr₁ hr₂ ↦ ?_
    rw [List.getElem_take, List.getElem_drop, List.getElem_infPrefix,
      ← hmatch r (take_drop_lt hr₁), getElem_tmMorph_pow_mapLetter n b hr₂]

/-- Walnut check `eval lemma11_a_1` (`arxiv3.tex:795`). -/
theorem walnut_lemma11_a_1 {i x : ℕ} (hx : ∃ n : ℕ, x = 2 ^ n)
    (hsame : ∀ t < x, TauCeti.thueMorse t = TauCeti.thueMorse (i + t)) (hi : i ≤ x) :
    i = 0 ∨ i = x := walnut_lemma11_a_aux false hx (fun t ht ↦ by simpa using hsame t ht) hi

/-- Walnut check `eval lemma11_a_2` (`arxiv3.tex:796`). -/
theorem walnut_lemma11_a_2 {i x : ℕ} (hx : ∃ n : ℕ, x = 2 ^ n)
    (hcomp : ∀ t < x, TauCeti.thueMorse t ≠ TauCeti.thueMorse (i + t)) (hi : i ≤ x) :
    i = 0 ∨ i = x :=
  walnut_lemma11_a_aux true hx
    (fun t ht ↦ by simpa using (Bool.eq_not.mpr (hcomp t ht).symm).symm) hi

private lemma walnut_lemma11_b_aux {i n : ℕ} (b : Bool) (hi : i ≤ 2 ^ n)
    (hmatch : ∀ t < 2 ^ n,
      xor b (TauCeti.thueMorse (5 * 2 ^ n + t)) = TauCeti.thueMorse (5 * 2 ^ n + i + t)) :
    (((tmMorph.pow n).expand [false, false]).drop i).take (2 ^ n) =
      (tmMorph.pow n).mapLetter b := by
  have h52 : List.infSlice TauCeti.thueMorse (5 * 2 ^ n) (2 * 2 ^ n) =
      (tmMorph.pow n).expand [false, false] := by
    rw [infSlice_thueMorse_mul_two_pow_mul 5 2 n, List.infSlice_def, List.range_succ,
      List.range_one, List.map_append, List.map_singleton, List.map_singleton, Nat.add_zero,
      thueMorse_five, thueMorse_six]; rfl
  rw [← h52]; refine List.ext_getElem (by simp; omega) fun r hr₁ hr₂ ↦ ?_
  rw [List.getElem_take, List.getElem_drop, List.getElem_infSlice,
    show 5 * 2 ^ n + (i + r) = 5 * 2 ^ n + i + r by omega, ← hmatch r (take_drop_lt hr₁),
    ThueMorse.thueMorse_mul_two_pow_add (take_drop_lt hr₁), thueMorse_five, Bool.false_xor,
    getElem_tmMorph_pow_mapLetter n b hr₂]

/-- Walnut check `eval lemma11_b_1` (`arxiv3.tex:799`). -/
theorem walnut_lemma11_b_1 {i x : ℕ} (hx : ∃ n : ℕ, x = 2 ^ n)
    (hsame : ∀ t < x, TauCeti.thueMorse (5 * x + t) = TauCeti.thueMorse (5 * x + i + t))
    (hi : i ≤ x) : i = 0 ∨ i = x := by
  rcases hx with ⟨n, rfl⟩; rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  · rcases (block_occurrences_tm_pow_eq_iff hn (by simp; omega)).mp
        (walnut_lemma11_b_aux false hi (fun t ht ↦ by simpa using hsame t ht)) with
      ⟨h0, _⟩ | ⟨_, hc⟩ | ⟨h2n, _⟩ <;> first | exact absurd hc (by decide) | tauto

/-- Walnut check `eval lemma11_b_2` (`arxiv3.tex:801`). -/
theorem walnut_lemma11_b_2 {i x : ℕ} (hx : ∃ n : ℕ, x = 2 ^ n)
    (hcomp : ∀ t < x, TauCeti.thueMorse (5 * x + t) ≠ TauCeti.thueMorse (5 * x + i + t))
    (hi : i ≤ x) : i = 0 ∨ 2 * i = x := by
  rcases hx with ⟨n, rfl⟩; rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact Or.inl rfl
    · exfalso; have h := hcomp 0 (by decide); simp [thueMorse_five, thueMorse_six] at h
  · rcases (block_occurrences_tm_pow_eq_iff hn (by simp; omega)).mp
        (walnut_lemma11_b_aux true hi
          (fun t ht ↦ by simpa using (Bool.eq_not.mpr (hcomp t ht).symm).symm)) with
      ⟨_, hc⟩ | ⟨hhalf, _⟩ | ⟨_, hc⟩
    · exact absurd hc (by decide)
    · exact Or.inr (by rw [hhalf, ← pow_succ', Nat.sub_add_cancel hn])
    · exact absurd hc (by decide)

private lemma walnut_lemma12_aux {k n : ℕ} (hgt : k < n) (hle : n ≤ 2 * k) (b : Bool)
    (hmatch : ∀ j < 2 * k - n, TauCeti.thueMorse j =
      if b then !(TauCeti.thueMorse (n - k + j)) else TauCeti.thueMorse (n - k + j)) :
    3 * k ≤ 2 * n ∧ (2 * n = 3 * k → ∃ m : ℕ, k = 2 ^ m) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact ⟨by omega, fun heq ↦ by omega⟩
  · let s := List.infPrefix TauCeti.thueMorse k; let s' := if b then s.bitCompl else s
    let u := s.take (n - k) ++ s'
    have hs : IsKPrefix k s := isKPrefix_iff_infPrefix.mpr (Or.inl rfl)
    have hs' : IsKPrefix k s' := by cases b <;> [exact hs; exact hs.bitCompl]
    have hu_len : u.length = n := by
      simp only [u, List.length_append, List.length_take, hs.length_eq, hs'.length_eq]; omega
    have hpre : s <+: u := by
      refine List.prefix_iff_eq_take.mpr (List.ext_getElem
        (by simp [hs.length_eq, hu_len, hgt.le]) fun j hj₁ _ ↦ ?_)
      have hj : j < k := by rwa [hs.length_eq] at hj₁
      rw [List.getElem_take]; by_cases hjnk : j < n - k
      · rw [List.getElem_append_left (by simp [hs.length_eq]; omega), List.getElem_take]
      · rw [List.getElem_append_right (by simp [hs.length_eq]; omega)]
        simp only [show (s.take (n - k)).length = n - k by simp [hs.length_eq]; omega]
        have hm := hmatch (j - (n - k)) (by omega)
        rw [show n - k + (j - (n - k)) = j by omega] at hm
        cases b <;> simp [s', s, List.bitCompl_def, List.getElem_infPrefix, hm]
    refine ⟨hu_len ▸ kPrefix_intersection_ge (by omega : 1 ≤ k) hs hs' hpre
      (List.suffix_append _ _) (hu_len ▸ hgt), fun heq ↦ ?_⟩
    obtain ⟨m, _, hm⟩ := (kPrefix_intersection_eq_iff (by omega : 1 ≤ k)).mp
      ⟨u, s, s', hs, hs', hpre, List.suffix_append _ _, hu_len ▸ hgt, by rw [hu_len, heq]⟩
    exact ⟨m, hm⟩

/-- Walnut check `eval lemma12_1a` (`arxiv3.tex:820`). -/
theorem walnut_lemma12_1a {k n : ℕ} (hgt : k < n) (hle : n ≤ 2 * k)
    (hsame : ∀ j < 2 * k - n, TauCeti.thueMorse j = TauCeti.thueMorse (n - k + j)) :
    3 * k ≤ 2 * n :=
  (walnut_lemma12_aux hgt hle false (fun j hj ↦ by simpa using hsame j hj)).1

/-- Walnut check `eval lemma12_1b` (`arxiv3.tex:821`). -/
theorem walnut_lemma12_1b {k n : ℕ} (hgt : k < n) (hle : n ≤ 2 * k)
    (hsame : ∀ j < 2 * k - n, TauCeti.thueMorse j = TauCeti.thueMorse (n - k + j))
    (heq : 2 * n = 3 * k) : ∃ m : ℕ, k = 2 ^ m :=
  (walnut_lemma12_aux hgt hle false (fun j hj ↦ by simpa using hsame j hj)).2 heq

/-- Walnut check `eval lemma12_2` (`arxiv3.tex:822`). -/
theorem walnut_lemma12_2 {k n : ℕ} (hgt : k < n) (hle : n ≤ 2 * k)
    (hcomp : ∀ j < 2 * k - n, TauCeti.thueMorse j ≠ TauCeti.thueMorse (n - k + j)) :
    3 * k ≤ 2 * n :=
  (walnut_lemma12_aux hgt hle true (fun j hj ↦ by simpa using Bool.eq_not.mpr (hcomp j hj))).1

/-- Walnut check `eval lemma12_2b` (`arxiv3.tex:823`). -/
theorem walnut_lemma12_2b {k n : ℕ} (hgt : k < n) (hle : n ≤ 2 * k)
    (hcomp : ∀ j < 2 * k - n, TauCeti.thueMorse j ≠ TauCeti.thueMorse (n - k + j))
    (heq : 2 * n = 3 * k) : ∃ m : ℕ, k = 2 ^ m :=
  (walnut_lemma12_aux hgt hle true (fun j hj ↦ by simpa using Bool.eq_not.mpr (hcomp j hj))).2 heq

/-- Walnut check `eval casea` (`arxiv3.tex:847`): factor `t[i..i+len-1]` with period
`p = m * 2 ^ n` (`Odd m`) has `len ≤ p + 3 * 2 ^ n`. -/
theorem walnut_tmper_casea {i len p m n : ℕ} (hm : Odd m) (hp_eq : p = m * 2 ^ n)
    (hp0 : 0 < p) (hplen : p ≤ len)
    (hper : ∀ j : ℕ, i ≤ j → j + p < i + len →
      TauCeti.thueMorse j = TauCeti.thueMorse (j + p)) : len ≤ p + 3 * 2 ^ n := by
  have hm_mod : m % 2 = 1 := Nat.odd_iff.mp hm
  rcases (by omega : m = 1 ∨ m = 3 ∨ 5 ≤ m) with rfl | rfl | _
  · rw [one_mul] at hp_eq; by_contra hgt
    refine ThueMorse.not_thueMorse_overlap (Nat.two_pow_pos n) i fun j hj ↦ ?_
    simpa [Nat.add_assoc, hp_eq, Nat.add_comm j (2 ^ n)] using
      hper (i + j) (by omega) (by rw [hp_eq]; omega)
  · by_contra hgt; set q := i / 2 ^ n; set r₀ := i % 2 ^ n
    have hr₀ := Nat.mod_lt i (Nat.two_pow_pos n)
    have hi_eq : i = q * 2 ^ n + r₀ := by rw [Nat.mul_comm]; exact (Nat.div_add_mod i (2 ^ n)).symm
    refine ThueMorse.not_thueMorse_overlap (m := 3) (by decide) q fun k hk ↦ ?_
    rcases k with _ | k'
    · have h0 := hper i le_rfl (by rw [hp_eq]; omega)
      rw [show i + p = i + 2 ^ n * 3 by rw [hp_eq, mul_comm]] at h0
      exact ((ThueMorse.thueMorse_div_two_pow_add_iff n i 3).mp h0.symm).symm
    · set j := (k' + 1) * 2 ^ n - r₀
      have h1 : 2 ^ n ≤ (k' + 1) * 2 ^ n := Nat.le_mul_of_pos_left _ (by omega)
      have hk3 : (k' + 1) * 2 ^ n ≤ 3 * 2 ^ n := Nat.mul_le_mul_right _ hk
      have h0 := hper (i + j) (by omega) (by rw [hp_eq]; omega)
      have hij : i + j = (q + (k' + 1)) * 2 ^ n := by
        rw [hi_eq, add_assoc, Nat.add_sub_cancel' (by omega)]; ring
      rw [hij, hp_eq, show (q + (k' + 1)) * 2 ^ n + 3 * 2 ^ n = (q + (k' + 1) + 3) * 2 ^ n by
          ring, mul_comm (q + (k' + 1)) (2 ^ n), mul_comm (q + (k' + 1) + 3) (2 ^ n),
        TauCeti.thueMorse_two_pow_mul, TauCeti.thueMorse_two_pow_mul] at h0
      simpa [Nat.add_right_comm] using h0
  · let u := List.infSlice TauCeti.thueMorse i len
    have hu_per : List.HasBoundedPeriod u p := by
      rw [List.hasBoundedPeriod_iff_getElem]; refine ⟨hp0, by simpa [u], fun j hj ↦ ?_⟩
      simp only [u, List.length_infSlice] at hj; simp only [u, List.getElem_infSlice]
      simpa [Nat.add_assoc] using hper (i + j) (by omega) (by omega)
    have hle := tm_factor_period_length_le hp_eq hm
      (List.isFactorOfInf_infSlice TauCeti.thueMorse i len) hu_per
    rw [List.length_infSlice] at hle; rw [hp_eq, ← add_mul]; exact hle

private lemma infPrefix_hasBoundedPeriod {k p : ℕ} (hp0 : 0 < p) (hpk : p ≤ k)
    (hper : ∀ j : ℕ, j + p < k → TauCeti.thueMorse j = TauCeti.thueMorse (j + p)) :
    List.HasBoundedPeriod (List.infPrefix TauCeti.thueMorse k) p := by
  rw [List.hasBoundedPeriod_iff_getElem]
  refine ⟨hp0, by rw [List.length_infPrefix]; exact hpk, fun j hj ↦ ?_⟩
  simp only [List.length_infPrefix] at hj; simp only [List.getElem_infPrefix]; exact hper j hj

/-- Walnut check `eval caseb_i` (`arxiv3.tex:849`). -/
theorem walnut_tmper_caseb_i {k p m n : ℕ} (hm : Odd m) (hp_eq : p = m * 2 ^ n)
    (hp0 : 0 < p) (hpk : p < k)
    (hper : ∀ j : ℕ, j + p < k → TauCeti.thueMorse j = TauCeti.thueMorse (j + p)) :
    m ≠ 1 ∧ k ≠ 2 ^ n := by
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hp_eq; omega)
  have hle : 2 ^ n ≤ p := by rw [hp_eq]; exact Nat.le_mul_of_pos_left _ hm1
  exact ⟨(kPrefix_proper_period_bound hp_eq hm hpk (isKPrefix_iff_infPrefix.mpr (Or.inl rfl))
    (infPrefix_hasBoundedPeriod hp0 hpk.le hper)).1, by omega⟩

/-- Walnut check `eval caseb_ii` (`arxiv3.tex:850`). -/
theorem walnut_tmper_caseb_ii {k n : ℕ} (hpk : 3 * 2 ^ n < k)
    (hper : ∀ j : ℕ, j + 3 * 2 ^ n < k →
      TauCeti.thueMorse j = TauCeti.thueMorse (j + 3 * 2 ^ n)) : k ≤ 5 * 2 ^ n :=
  (kPrefix_proper_period_bound rfl (by decide) hpk (isKPrefix_iff_infPrefix.mpr (Or.inl rfl))
    (infPrefix_hasBoundedPeriod (Nat.mul_pos (by decide) (Nat.two_pow_pos n)) hpk.le hper)).2.1 rfl

/-- Walnut check `eval caseb_iii` (`arxiv3.tex:852`). -/
theorem walnut_tmper_caseb_iii {k n : ℕ} (hpk : 5 * 2 ^ n < k)
    (hper : ∀ j : ℕ, j + 5 * 2 ^ n < k →
      TauCeti.thueMorse j = TauCeti.thueMorse (j + 5 * 2 ^ n)) : k ≤ 6 * 2 ^ n :=
  (kPrefix_proper_period_bound rfl (by decide) hpk (isKPrefix_iff_infPrefix.mpr (Or.inl rfl))
    (infPrefix_hasBoundedPeriod (Nat.mul_pos (by decide) (Nat.two_pow_pos n)) hpk.le hper)).2.2 rfl

end WalnutBasics

/-! ### 2. Theorem `t:automaton`, Markov Chain, Density `1 / 3`, and Suffix `100` -/

section AutomatonAndDensity

private lemma expand_eq_subst {β : Type*} (h : WordMorphism β) (w : List β) :
    h.expand w = List.subst h.mapLetter w := by rw [WordMorphism.expand_def, List.subst_def]

private lemma exists_odd_mul_two_pow_pos {p : ℕ} (hp : 0 < p) :
    ∃ m n : ℕ, Odd m ∧ p = m * 2 ^ n := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    rcases Nat.even_or_odd p with ⟨k, rfl⟩ | hp_odd
    · obtain ⟨m, n, hm, heq⟩ := ih k (by omega) (by omega)
      exact ⟨m, n + 1, hm, by rw [heq, pow_succ]; ring⟩
    · exact ⟨p, 0, hp_odd, by simp⟩

open ProbabilityTheory (HasAsymptoticDensity IsStochasticMatrix natInitialCount
  natInitialDensity hasAsymptoticDensity_iff isStochasticMatrix_iff isStationaryMeasure_iff
  isProbDist_def natInitialCount_def natInitialCount_le natInitialDensity_def)

private lemma msdBits_zero : msdBits 0 = [] := by rw [msdBits_def]; simp

private lemma msdBits_two_mul {n : ℕ} (hn : n ≠ 0) : msdBits (2 * n) = msdBits n ++ [false] := by
  have hd : Nat.digits 2 (2 * n) = 0 :: Nat.digits 2 n := by
    rw [← zero_add (2 * n)]; exact Nat.digits_add 2 (by decide) 0 n (by decide) (Or.inr hn)
  rw [msdBits_def, msdBits_def, hd, List.reverse_cons, List.map_append]; rfl

private lemma msdBits_two_mul_add_one (n : ℕ) : msdBits (2 * n + 1) = msdBits n ++ [true] := by
  have hd : Nat.digits 2 (2 * n + 1) = 1 :: Nat.digits 2 n := by
    rw [add_comm]; exact Nat.digits_add 2 (by decide) 1 n (by decide) (Or.inl (by decide))
  rw [msdBits_def, msdBits_def, hd, List.reverse_cons, List.map_append]; rfl

private lemma hc3DFA_eval_two_mul_add_one (m : ℕ) :
    (hc3DFA.eval (msdBits (2 * m + 1)) ∈ hc3DFA.accept ↔ hc3DFA.eval (msdBits m) ∈ hc3DFA.accept) ∧
      (hc3DFA.eval (msdBits (2 * m + 1)) = 1 ∨ hc3DFA.eval (msdBits (2 * m + 1)) = 3) := by
  rw [msdBits_two_mul_add_one, DFA.eval, hc3DFA_start, DFA.evalFrom_append_singleton]
  generalize hc3DFA.evalFrom 0 (msdBits m) = q; fin_cases q <;> simp

private lemma hc3DFA_evalFrom_one_two_replicate_false (e : ℕ) :
    hc3DFA.evalFrom 1 (List.replicate e false) = (if Even e then 1 else 2) ∧
      hc3DFA.evalFrom 2 (List.replicate e false) = (if Even e then 2 else 1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [List.replicate_succ, DFA.evalFrom_cons, DFA.evalFrom_cons,
      hc3DFA_step_one_false, hc3DFA_step_two_false, ih.2, ih.1]
    by_cases h : Even e <;> simp [h, Nat.even_add_one]

private lemma hc3DFA_evalFrom_replicate_false {q : Fin 4} (hq : q = 1 ∨ q = 3) {e : ℕ}
    (he : 1 ≤ e) : hc3DFA.evalFrom q (List.replicate e false) = if Odd e then 2 else 1 := by
  rcases hq with rfl | rfl
  · rw [(hc3DFA_evalFrom_one_two_replicate_false e).1]
    by_cases h : Odd e <;> simp [h, Nat.not_odd_iff_even.mp]
  · obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    rw [List.replicate_succ, DFA.evalFrom_cons, hc3DFA_step_three_false,
      (hc3DFA_evalFrom_one_two_replicate_false e').2]
    by_cases h : Even e' <;> simp [h, Nat.odd_add_one]

private lemma truncTM_two_mul_eq_comp (m : ℕ) : truncTM (2 * m) = tmMorph.comp (truncTM m) := by
  apply WordMorphism.ext; funext b; rw [WordMorphism.comp_mapLetter]
  cases b <;> simp only [truncTM_mapLetter_false, truncTM_mapLetter_true, mul_comm 2 m]
  · rw [← pow_one 2, infPrefix_thueMorse_mul_two_pow, WordMorphism.pow_one]
  · rw [← pow_one 2, infPrefix_thueMorse_mul_two_pow, WordMorphism.pow_one, tmMorph_expand_bitCompl]

private lemma isCubefree_tmMorph_comp_iff {h : WordMorphism Bool} :
    IsExtPowerFreeMorphism (ExtReal.ofReal 3) (tmMorph.comp h) ↔
      IsExtPowerFreeMorphism (ExtReal.ofReal 3) h := by
  refine ⟨fun hcomp w hw ↦ ?_, fun hh ↦ (tmMorph_extPowerFree (by simp; norm_num)).comp hh⟩
  rw [isExtPowerFreeWord_three_iff]; intro u hu hinf
  have htm := hcomp w hw; rw [WordMorphism.expand_comp, isExtPowerFreeWord_three_iff] at htm
  apply htm (tmMorph.expand u) fun hnil ↦ hu (List.length_eq_zero_iff.mp (by
    have := congrArg List.length hnil
    simp only [isUniformMorphism_tmMorph.length_expand, List.length_nil] at this; omega))
  rw [← WordMorphism.expand_append, ← WordMorphism.expand_append]
  exact tmMorph.expand_infix_of_infix hinf

private lemma msdBits_mul_two_pow_odd (j e : ℕ) :
    msdBits ((2 * j + 1) * 2 ^ e) = msdBits (2 * j + 1) ++ List.replicate e false := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ 2, msdBits_two_mul (by positivity), ih,
      List.replicate_succ', List.append_assoc]

private lemma truncTM_eq_clipFactorMorph (k : ℕ) :
    truncTM k = clipFactorMorph (List.infPrefix TauCeti.thueMorse k) := by
  rw [truncTM_eq_clipTM, clipTM_def, List.infSlice_zero_left]

private lemma thueMorse_odd_mul_two_pow_sub_one (j e : ℕ) :
    TauCeti.thueMorse ((2 * j + 1) * 2 ^ e - 1) =
      xor (TauCeti.thueMorse j) (decide (e % 2 = 1)) := by
  have h2e : 1 ≤ 2 ^ e := Nat.two_pow_pos e
  rw [show (2 * j + 1) * 2 ^ e - 1 = (2 * j) * 2 ^ e + (2 ^ e - 1) by rw [add_mul, one_mul]; omega,
    ThueMorse.thueMorse_mul_two_pow_add (by omega : 2 ^ e - 1 < 2 ^ e),
    TauCeti.thueMorse_two_mul, ThueMorse.thueMorse_two_pow_sub_one e, Bool.xor_comm]

/-- Theorem `t:automaton` (`arxiv3.tex:1021-1030`): `truncTM (k + 1)` is cubefree iff `msdBits k`
is accepted by `hc3DFA` (Figure 1). -/
theorem isCubefree_truncTM_succ_iff_hc3DFA (k : ℕ) :
    IsExtPowerFreeMorphism (ExtReal.ofReal 3) (truncTM (k + 1)) ↔
      hc3DFA.eval (msdBits k) ∈ hc3DFA.accept := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · have hid (w : List Bool) : (truncTM 1).expand w = w := by
        induction w with | nil => rfl | cons b w ihw =>
          rw [WordMorphism.expand_cons, ihw]
          cases b <;> simp [truncTM_mapLetter_false, truncTM_mapLetter_true, List.infPrefix_one,
            TauCeti.thueMorse_zero, List.bitCompl_def]
      simp only [Nat.zero_add, msdBits_zero, DFA.eval_nil, hc3DFA_start, hc3DFA_mem_accept_iff,
        true_or, iff_true]; exact fun w hw ↦ by rwa [hid w]
    · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · obtain ⟨o, e, ho_odd, hk_eq⟩ := exists_odd_mul_two_pow_pos (by omega : 0 < m + m)
        obtain ⟨j, hj⟩ : ∃ j, o = 2 * j + 1 := ⟨o / 2, by have := Nat.odd_iff.mp ho_odd; omega⟩
        subst hj; have he1 : 1 ≤ e := by
          by_contra he0; have hez : e = 0 := (by omega)
          subst hez; simp at hk_eq; omega
        have heval : hc3DFA.eval (msdBits (m + m)) = if Odd e then 2 else 1 := by
          rw [hk_eq, msdBits_mul_two_pow_odd, DFA.eval, hc3DFA_start, DFA.evalFrom_of_append]
          exact hc3DFA_evalFrom_replicate_false (hc3DFA_eval_two_mul_add_one j).2 he1
        by_cases hodd_e : Odd e
        · have hnot : ¬ (hc3DFA.eval (msdBits (m + m)) ∈ hc3DFA.accept) := by simp [heval, hodd_e]
          simp only [hnot, iff_false]
          have htm_k : TauCeti.thueMorse (m + m) = !(TauCeti.thueMorse j) := by
            rw [hk_eq, mul_comm, TauCeti.thueMorse_two_pow_mul, TauCeti.thueMorse_two_mul_add_one]
          have htm_km1 : TauCeti.thueMorse (m + m - 1) = !(TauCeti.thueMorse j) := by
            rw [hk_eq, thueMorse_odd_mul_two_pow_sub_one, decide_eq_true (Nat.odd_iff.mp hodd_e)]
            cases TauCeti.thueMorse j <;> decide
          have hsuf : [!(TauCeti.thueMorse j), !(TauCeti.thueMorse j)] <:+
              List.infPrefix TauCeti.thueMorse (m + m + 1) := by
            rw [show m + m + 1 = (m + m - 1) + 1 + 1 by omega, List.infPrefix_succ,
              List.infPrefix_succ, List.append_assoc,
              show m + m - 1 + 1 = m + m by omega, htm_km1, htm_k]; exact List.suffix_append _ _
          rw [truncTM_eq_clipFactorMorph]
          exact not_isCubefree_clipFactorMorph_of_prefix_or_suffix
            ⟨!(TauCeti.thueMorse j), Or.inr (Or.inr (Or.inl hsuf))⟩
        · have hacc_1 : hc3DFA.eval (msdBits (m + m)) ∈ hc3DFA.accept := by simp [heval, hodd_e]
          simp only [hacc_1, iff_true]
          have he2 : 2 ≤ e := by have := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hodd_e); omega
          set q := (2 * j + 1) * 2 ^ (e - 2); set r := q - 1
          have hq1 : 1 ≤ q := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
          have hk4 : m + m = 4 * q := by rw [hk_eq, show e = (e - 2) + 2 by omega, pow_add]; ring
          have htm_r : TauCeti.thueMorse r = TauCeti.thueMorse j := by
            have he2_ev : (e - 2) % 2 = 0 := by
              have := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hodd_e); omega
            simp [r, q, thueMorse_odd_mul_two_pow_sub_one, he2_ev]
          have hslice (s : ℕ) (hs : s < 3) : TauCeti.thueMorse (4 * r + (s + 1)) =
              xor (TauCeti.thueMorse (s + 1)) (TauCeti.thueMorse r) := by
            rw [show 4 * r + (s + 1) = r * 2 ^ 2 + (s + 1) by ring,
              ThueMorse.thueMorse_mul_two_pow_add (by omega : s + 1 < 2 ^ 2), Bool.xor_comm]
          have ht2 : TauCeti.thueMorse 2 = true := by simpa using TauCeti.thueMorse_two_pow 1
          have ht3 : TauCeti.thueMorse 3 = false := by
            rw [show (3 : ℕ) = 2 ^ 1 + 1 by decide,
              TauCeti.thueMorse_two_pow_add (by decide : 1 < 2 ^ 1), TauCeti.thueMorse_one]; rfl
          have h1 : TauCeti.thueMorse (4 * r + 1) = !(TauCeti.thueMorse j) := by
            simpa [htm_r, TauCeti.thueMorse_one] using hslice 0 (by decide)
          have h2 : TauCeti.thueMorse (4 * r + 2) = !(TauCeti.thueMorse j) := by
            simpa [htm_r, ht2] using hslice 1 (by decide)
          have h3 : TauCeti.thueMorse (4 * r + 3) = TauCeti.thueMorse j := by
            simpa [htm_r, ht3] using hslice 2 (by decide)
          have h4 : TauCeti.thueMorse (4 * r + 4) = !(TauCeti.thueMorse j) := by
            rw [show 4 * r + 4 = 2 ^ 2 * q by omega, TauCeti.thueMorse_two_pow_mul]
            dsimp only [q]; rw [mul_comm, TauCeti.thueMorse_two_pow_mul,
              TauCeti.thueMorse_two_mul_add_one]
          have hpre4 : [false, true, true, false] <+:
              List.infPrefix TauCeti.thueMorse (m + m + 1) :=
            (show List.infPrefix TauCeti.thueMorse 4 = [false, true, true, false] by
              rw [show (4 : ℕ) = min 4 16 by decide, ← List.infPrefix_take,
                ThueMorse.infPrefix_thueMorse_sixteen]; rfl) ▸
                List.infPrefix_prefix_of_le (by omega)
          have hsuf4 : [!(TauCeti.thueMorse j), !(TauCeti.thueMorse j), TauCeti.thueMorse j,
              !(TauCeti.thueMorse j)] <:+ List.infPrefix TauCeti.thueMorse (m + m + 1) := by
            rw [show m + m + 1 = (4 * r + 1) + 4 by omega, List.infPrefix_add,
              show (4 : ℕ) = 3 + 1 by rfl, List.infSlice_succ, List.infSlice_succ,
              List.infSlice_succ, List.infSlice_one, h1, h2, h3, h4]; exact List.suffix_append _ _
          have hshape : HasClippedCubefreeShape (List.infPrefix TauCeti.thueMorse (m + m + 1)) := by
            rw [hasClippedCubefreeShape_iff]; refine Or.inl ⟨Or.inl hpre4, ?_⟩
            cases htj : TauCeti.thueMorse j <;>
              simp only [htj, Bool.not_false, Bool.not_true] at hsuf4 <;>
              [exact Or.inr hsuf4; exact Or.inl hsuf4]
          rw [truncTM_eq_clipFactorMorph]
          exact isCubefree_clipFactorMorph (List.isFactorOfInf_infPrefix TauCeti.thueMorse _) hshape
      · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, truncTM_two_mul_eq_comp,
          isCubefree_tmMorph_comp_iff, ih m (by omega), (hc3DFA_eval_two_mul_add_one m).1]

/-- Transition matrix of the uniformly random walk on `hc3DFA`. -/
noncomputable def hc3MarkovMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun q j ↦ (if hc3DFA.step q false = j then (1 / 2 : ℝ) else 0) +
    (if hc3DFA.step q true = j then (1 / 2 : ℝ) else 0)

/-- Definitional unfolding of `hc3MarkovMatrix`. -/
lemma hc3MarkovMatrix_def : hc3MarkovMatrix = Matrix.of fun q j ↦
    (if hc3DFA.step q false = j then (1 / 2 : ℝ) else 0) +
      (if hc3DFA.step q true = j then (1 / 2 : ℝ) else 0) := by unfold hc3MarkovMatrix; rfl

@[simp] lemma hc3MarkovMatrix_apply (q j : Fin 4) :
    hc3MarkovMatrix q j = (if hc3DFA.step q false = j then (1 / 2 : ℝ) else 0) +
      (if hc3DFA.step q true = j then (1 / 2 : ℝ) else 0) := by
  rw [hc3MarkovMatrix_def, Matrix.of_apply]

/-- Limit probability distribution `(0, 1/3, 1/3, 1/3)` of the random walk on `hc3DFA`. -/
noncomputable def hc3Stationary : Fin 4 → ℝ := ![0, 1 / 3, 1 / 3, 1 / 3]

/-- Definitional unfolding of `hc3Stationary`. -/
lemma hc3Stationary_def : hc3Stationary = ![0, 1 / 3, 1 / 3, 1 / 3] := by
  unfold hc3Stationary; rfl

@[simp] lemma hc3Stationary_zero : hc3Stationary 0 = 0 := by rw [hc3Stationary_def]; rfl
@[simp] lemma hc3Stationary_one : hc3Stationary 1 = 1 / 3 := by rw [hc3Stationary_def]; rfl
@[simp] lemma hc3Stationary_two : hc3Stationary 2 = 1 / 3 := by rw [hc3Stationary_def]; rfl
@[simp] lemma hc3Stationary_three : hc3Stationary 3 = 1 / 3 := by rw [hc3Stationary_def]; rfl

/-- `hc3MarkovMatrix` is row-stochastic. -/
theorem isStochasticMatrix_hc3MarkovMatrix : IsStochasticMatrix hc3MarkovMatrix := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun q j ↦ by rw [hc3MarkovMatrix_apply]; positivity, fun q ↦ ?_⟩
  rw [Fin.sum_univ_four]; fin_cases q <;> simp <;> norm_num

private lemma hc3MarkovMatrix_pow_mul_ge (a b : ℕ) (i r j : Fin 4) :
    (hc3MarkovMatrix ^ a) i r * (hc3MarkovMatrix ^ b) r j ≤ (hc3MarkovMatrix ^ (a + b)) i j := by
  rw [pow_add, Matrix.mul_apply]
  exact Finset.single_le_sum (fun k _ ↦ mul_nonneg
    ((isStochasticMatrix_hc3MarkovMatrix.pow a).nonneg i k)
    ((isStochasticMatrix_hc3MarkovMatrix.pow b).nonneg k j)) (Finset.mem_univ r)

/-- `hc3MarkovMatrix` is a unichain Markov transition matrix. -/
theorem isUnichain_hc3MarkovMatrix : hc3MarkovMatrix.IsUnichain := by
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos isStochasticMatrix_hc3MarkovMatrix]
  refine ⟨1, fun x ↦ ?_⟩; fin_cases x
  · exact ⟨1, by simp [pow_one]⟩
  · exact ⟨1, by simp [pow_one]⟩
  · exact ⟨1, by simp [pow_one]⟩
  · refine ⟨2, lt_of_lt_of_le (by norm_num : (0 : ℝ) < (1 / 2) * (1 / 2)) ?_⟩
    simpa [pow_one] using hc3MarkovMatrix_pow_mul_ge 1 1 3 2 1

private lemma hc3MarkovMatrix_pow_nonzero_zero (m : ℕ) {x : Fin 4} (hx : x ≠ 0) :
    (hc3MarkovMatrix ^ m) x 0 = 0 := by
  induction m generalizing x with
  | zero => simp [hx]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_four]
    have h0 : hc3MarkovMatrix x 0 = 0 := by fin_cases x <;> first | exact absurd rfl hx | simp
    rw [h0, zero_mul, zero_add]
    simp [ih (by decide : (1 : Fin 4) ≠ 0), ih (by decide : (2 : Fin 4) ≠ 0),
      ih (by decide : (3 : Fin 4) ≠ 0)]

/-- The unique closed communicating class of `hc3MarkovMatrix` is `{1, 2, 3}`. -/
theorem uniqueClosedClass_hc3MarkovMatrix :
    isUnichain_hc3MarkovMatrix.uniqueClosedClass = ({1, 2, 3} : Set (Fin 4)) := by
  symm; refine isUnichain_hc3MarkovMatrix.uniqueClosedClass_eq ⟨⟨1, ?_⟩, ?_⟩
  · ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    fin_cases z
    · refine ⟨fun h ↦ absurd h (by decide), fun ⟨⟨m, hm⟩, _⟩ ↦ ?_⟩
      have hm0 := hc3MarkovMatrix_pow_nonzero_zero m (by decide : (1 : Fin 4) ≠ 0)
      change 0 < (hc3MarkovMatrix ^ m) 1 0 at hm; linarith
    · exact ⟨fun _ ↦ ⟨⟨1, by simp [pow_one]⟩, ⟨1, by simp [pow_one]⟩⟩, fun _ ↦ Or.inl rfl⟩
    · exact ⟨fun _ ↦ ⟨⟨1, by simp [pow_one]⟩, ⟨1, by simp [pow_one]⟩⟩, fun _ ↦ Or.inr (Or.inl rfl)⟩
    · refine ⟨fun _ ↦ ⟨⟨2, ?_⟩, ⟨2, ?_⟩⟩, fun _ ↦ Or.inr (Or.inr rfl)⟩
      · refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < (1 / 2) * (1 / 2)) ?_
        simpa [pow_one] using hc3MarkovMatrix_pow_mul_ge 1 1 1 2 3
      · refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < (1 / 2) * (1 / 2)) ?_
        simpa [pow_one] using hc3MarkovMatrix_pow_mul_ge 1 1 3 2 1
  · intro x hx z hz; have hz0 : z = 0 := by fin_cases z <;> simp_all
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    subst hz0; fin_cases x <;> first | exact absurd rfl hx0 | simp

/-- The unique stationary distribution of `hc3MarkovMatrix` equals `hc3Stationary`. -/
theorem stationary_hc3MarkovMatrix_eq : isUnichain_hc3MarkovMatrix.stationary = hc3Stationary := by
  symm; refine isUnichain_hc3MarkovMatrix.eq_stationary ?_ ?_
  · rw [isProbDist_def]
    exact ⟨fun x ↦ by fin_cases x <;> norm_num, by rw [Fin.sum_univ_four]; norm_num⟩
  · rw [isStationaryMeasure_iff]
    ext j; rw [Matrix.vecMul, dotProduct, Fin.sum_univ_four]; fin_cases j <;> simp <;> norm_num

private lemma hc3MarkovMatrix_pow_diag_ge (q : Fin 4) (hq : hc3MarkovMatrix q q = 1 / 2) (k : ℕ) :
    (1 / 2 : ℝ) ^ k ≤ (hc3MarkovMatrix ^ k) q q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]; have h := hc3MarkovMatrix_pow_mul_ge k 1 q q q; rw [pow_one, hq] at h
    exact le_trans (mul_le_mul_of_nonneg_right ih (by norm_num)) h

/-- Limit probabilities (`arxiv3.tex:1061-1065`): `(hc3MarkovMatrix ^ n) q j → hc3Stationary j`. -/
theorem tendsto_hc3MarkovMatrix_pow (q j : Fin 4) :
    Tendsto (fun n : ℕ ↦ (hc3MarkovMatrix ^ n) q j) atTop (𝓝 (hc3Stationary j)) := by
  have hAp : ∀ x ∈ isUnichain_hc3MarkovMatrix.uniqueClosedClass,
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (hc3MarkovMatrix ^ k) x x := by
    intro x hx; rw [uniqueClosedClass_hc3MarkovMatrix] at hx; refine ⟨2, fun k hk ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact lt_of_lt_of_le (by positivity) (hc3MarkovMatrix_pow_diag_ge 1 (by simp) k)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      have h1k' := hc3MarkovMatrix_pow_diag_ge 1 (by simp) k'
      have hs1 := hc3MarkovMatrix_pow_mul_ge 1 k' 2 1 1; rw [pow_one] at hs1
      have hs2 := hc3MarkovMatrix_pow_mul_ge (1 + k') 1 2 1 2; rw [pow_one] at hs2
      have h21 : hc3MarkovMatrix 2 1 = 1 / 2 := by simp
      have h12 : hc3MarkovMatrix 1 2 = 1 / 2 := by simp
      rw [h21] at hs1; rw [h12] at hs2
      have hle : (1 / 2 : ℝ) * (1 / 2) ^ k' * (1 / 2) ≤ (hc3MarkovMatrix ^ (1 + k' + 1)) 2 2 := by
        nlinarith
      rw [show k' + 2 = 1 + k' + 1 by omega]; exact lt_of_lt_of_le (by positivity) hle
    · exact lt_of_lt_of_le (by positivity) (hc3MarkovMatrix_pow_diag_ge 3 (by simp) k)
  simpa [stationary_hc3MarkovMatrix_eq] using
    isUnichain_hc3MarkovMatrix.tendsto_pow_of_isAperiodic_on_closedClass hAp q j

private def bitsOfLen : ℕ → ℕ → List Bool
  | 0, _ => []
  | m + 1, r => bitsOfLen m (r / 2) ++ [decide (r % 2 = 1)]

private lemma msdBits_mul_pow_add (m : ℕ) :
    ∀ {q r : ℕ}, 1 ≤ q → r < 2 ^ m → msdBits (q * 2 ^ m + r) = msdBits q ++ bitsOfLen m r := by
  induction m with
  | zero =>
    intro q r _ hr; obtain rfl : r = 0 := Nat.lt_one_iff.mp (by simpa using hr); simp [bitsOfLen]
  | succ m ih =>
    intro q r hq hr; have hr2 : r / 2 < 2 ^ m := by rw [pow_succ'] at hr; omega
    have hq_ne : q * 2 ^ m + r / 2 ≠ 0 := Nat.ne_of_gt (by positivity)
    have hpow : q * 2 ^ (m + 1) + r = 2 * (q * 2 ^ m + r / 2) + r % 2 := by
      have hdm := Nat.div_add_mod r 2; rw [pow_succ']; linarith
    rw [hpow, bitsOfLen]; rcases Nat.mod_two_eq_zero_or_one r with hr0 | hr1
    · rw [hr0, Nat.add_zero, msdBits_two_mul hq_ne, ih hq hr2, List.append_assoc]; rfl
    · rw [hr1, msdBits_two_mul_add_one, ih hq hr2, List.append_assoc]; rfl

private lemma sum_range_two_mul (M : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ Finset.range (2 * M), f r) = ∑ r' ∈ Finset.range M, (f (2 * r') + f (2 * r' + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]; ring

private lemma blockCount_eq_pow (q j : Fin 4) (m : ℕ) :
    (∑ r ∈ Finset.range (2 ^ m),
      (if hc3DFA.evalFrom q (bitsOfLen m r) = j then (1 : ℝ) else 0)) =
      (2 ^ m : ℝ) * (hc3MarkovMatrix ^ m) q j := by
  induction m generalizing q j with
  | zero => by_cases hqj : q = j <;> simp [bitsOfLen, hqj]
  | succ m ih =>
    have hev (r') : bitsOfLen (m + 1) (2 * r') = bitsOfLen m r' ++ [false] := by simp [bitsOfLen]
    have hodd (r') : bitsOfLen (m + 1) (2 * r' + 1) = bitsOfLen m r' ++ [true] := by
      simp [bitsOfLen, show (2 * r' + 1) / 2 = r' by omega]
    rw [pow_succ', sum_range_two_mul, Finset.sum_add_distrib]
    simp_rw [hev, hodd, DFA.evalFrom_append_singleton]
    have hsplit (b : Bool) : (∑ r' ∈ Finset.range (2 ^ m),
        (if hc3DFA.step (hc3DFA.evalFrom q (bitsOfLen m r')) b = j then (1 : ℝ) else 0)) =
        ∑ s : Fin 4, (2 ^ m : ℝ) * (hc3MarkovMatrix ^ m) q s *
          (if hc3DFA.step s b = j then (1 : ℝ) else 0) := by
      have h1 (r') : (if hc3DFA.step (hc3DFA.evalFrom q (bitsOfLen m r')) b = j then (1 : ℝ)
          else 0) = ∑ s : Fin 4, (if hc3DFA.evalFrom q (bitsOfLen m r') = s then (1 : ℝ) else 0) *
            (if hc3DFA.step s b = j then (1 : ℝ) else 0) := by
        rw [Finset.sum_eq_single (hc3DFA.evalFrom q (bitsOfLen m r'))]
        · simp
        · intro s _ hs; simp [hs.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.sum_mul, ih q s]
    rw [hsplit false, hsplit true, ← Finset.sum_add_distrib, pow_succ', pow_succ,
      Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [hc3MarkovMatrix_apply]
    by_cases hsf : hc3DFA.step s false = j <;> by_cases hst : hc3DFA.step s true = j <;>
      simp [hsf, hst] <;> ring

private lemma blockCount_accept_eq (q : Fin 4) (m : ℕ) :
    (∑ r ∈ Finset.range (2 ^ m), (if hc3DFA.evalFrom q (bitsOfLen m r) = 0 ∨
        hc3DFA.evalFrom q (bitsOfLen m r) = 1 then (1 : ℝ) else 0)) =
      (2 ^ m : ℝ) * ((hc3MarkovMatrix ^ m) q 0 + (hc3MarkovMatrix ^ m) q 1) := by
  have hcard (r) (_ : r ∈ Finset.range (2 ^ m)) :
      (if hc3DFA.evalFrom q (bitsOfLen m r) = 0 ∨
          hc3DFA.evalFrom q (bitsOfLen m r) = 1 then (1 : ℝ) else 0) =
      (if hc3DFA.evalFrom q (bitsOfLen m r) = 0 then (1 : ℝ) else 0) +
        (if hc3DFA.evalFrom q (bitsOfLen m r) = 1 then (1 : ℝ) else 0) := by
    generalize hc3DFA.evalFrom q (bitsOfLen m r) = s; fin_cases s <;> simp
  rw [Finset.sum_congr rfl hcard, Finset.sum_add_distrib,
    blockCount_eq_pow q 0 m, blockCount_eq_pow q 1 m, mul_add]

private lemma natInitialCount_add_eq (A : Set ℕ) (a b : ℕ) : natInitialCount A (a + b) =
    natInitialCount A a + ∑ r ∈ Finset.range b, A.indicator 1 (a + r) := by
  induction b with | zero => simp | succ b ih =>
    rw [← add_assoc, natInitialCount_def, Finset.sum_range_succ, ← natInitialCount_def, ih,
      Finset.sum_range_succ]; ring

/-- Asymptotic density `1 / 3` (`arxiv3.tex:1062-1064`): `{k | hc3DFA.eval (msdBits k) ∈ accept}`
has natural density `1 / 3`. -/
theorem hasAsymptoticDensity_hc3DFA_accepts :
    HasAsymptoticDensity {k : ℕ | hc3DFA.eval (msdBits k) ∈ hc3DFA.accept} (1 / 3) := by
  classical
  let A : Set ℕ := {k : ℕ | hc3DFA.eval (msdBits k) ∈ hc3DFA.accept}
  rw [hasAsymptoticDensity_iff, Metric.tendsto_atTop]; intro ε hε
  have hev_all : ∀ᶠ m in atTop, ∀ q : Fin 4,
      |(hc3MarkovMatrix ^ m) q 0 + (hc3MarkovMatrix ^ m) q 1 - 1 / 3| < ε / 2 := by
    have hev (q : Fin 4) : ∀ᶠ m in atTop,
        |(hc3MarkovMatrix ^ m) q 0 + (hc3MarkovMatrix ^ m) q 1 - 1 / 3| < ε / 2 := by
      have hlim := (tendsto_hc3MarkovMatrix_pow q 0).add (tendsto_hc3MarkovMatrix_pow q 1)
      rw [hc3Stationary_zero, hc3Stationary_one, zero_add] at hlim
      filter_upwards [Filter.eventually_atTop.mpr
        ((Metric.tendsto_atTop.mp hlim) (ε / 2) (by positivity))] with m hm
      simpa [Real.dist_eq] using hm
    filter_upwards [hev 0, hev 1, hev 2, hev 3] with m h0 h1 h2 h3 q; fin_cases q <;> assumption
  obtain ⟨m, hm_eps, _⟩ := (hev_all.and (eventually_ge_atTop 1)).exists
  let B : ℕ := 2 ^ m; have hB : 0 < B := Nat.two_pow_pos m
  have hB_r : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (6 * (B : ℝ) / ε)
  refine ⟨max N₀ (2 * B), fun N hN ↦ ?_⟩
  have hNB := le_trans (le_max_right _ _) hN; have hNN0 := le_trans (le_max_left _ _) hN
  have hN_pos : 0 < N := by omega
  set Q := N / B
  have hQ2 : 2 ≤ Q := (Nat.le_div_iff_mul_le hB).mpr hNB
  have hQ_mul := Nat.div_mul_le_self N B; have hN_lt : N < Q * B + B := Nat.lt_div_mul_add hB
  have hblk (q : ℕ) (hq : 1 ≤ q) : |(∑ r ∈ Finset.range B, A.indicator (1 : ℕ → ℝ)
      (q * B + r)) - (B : ℝ) * (1 / 3)| ≤ (B : ℝ) * (ε / 2) := by
    let s := hc3DFA.eval (msdBits q)
    have heq (r) (hr : r ∈ Finset.range B) : A.indicator (1 : ℕ → ℝ) (q * B + r) =
        if hc3DFA.evalFrom s (bitsOfLen m r) = 0 ∨
          hc3DFA.evalFrom s (bitsOfLen m r) = 1 then (1 : ℝ) else 0 := by
      simp only [A, B, Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq,
        msdBits_mul_pow_add m hq (Finset.mem_range.mp hr), DFA.eval, hc3DFA_start,
        DFA.evalFrom_of_append, hc3DFA_mem_accept_iff]; rfl
    rw [Finset.sum_congr rfl heq, blockCount_accept_eq s m, show (2 ^ m : ℝ) = B by norm_cast,
      ← mul_sub, abs_mul, abs_of_pos hB_r]
    exact mul_le_mul_of_nonneg_left (hm_eps s).le hB_r.le
  have hind (t : ℕ) : |(natInitialCount A ((t + 1) * B) : ℝ) - (t : ℝ) * B * (1 / 3)| ≤
      (B : ℝ) + (t : ℝ) * B * (ε / 2) := by
    induction t with
    | zero =>
      simp only [one_mul, Nat.cast_zero, zero_mul, sub_zero, zero_add]
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast natInitialCount_le A B
    | succ t ih =>
      have h1 : natInitialCount A ((t + 1 + 1) * B) = natInitialCount A ((t + 1) * B) +
          ∑ r ∈ Finset.range B, A.indicator 1 ((t + 1) * B + r) := by
        rw [Nat.add_one_mul (t + 1) B, natInitialCount_add_eq]
      have hcast : ((∑ r ∈ Finset.range B, A.indicator 1 ((t + 1) * B + r) : ℕ) : ℝ) =
          ∑ r ∈ Finset.range B, A.indicator (1 : ℕ → ℝ) ((t + 1) * B + r) := by
        rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun r _ ↦ by
          by_cases hrA : (t + 1) * B + r ∈ A <;> simp [hrA]
      rw [h1, Nat.cast_add, hcast]
      calc |(natInitialCount A ((t + 1) * B) : ℝ) + (∑ r ∈ Finset.range B,
            A.indicator (1 : ℕ → ℝ) ((t + 1) * B + r)) - ((t + 1 : ℕ) : ℝ) * B * (1 / 3)|
          = |((natInitialCount A ((t + 1) * B) : ℝ) - (t : ℝ) * B * (1 / 3)) + ((∑ r ∈
              Finset.range B, A.indicator (1 : ℕ → ℝ) ((t + 1) * B + r)) - B * (1 / 3))| := by
            push_cast; ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add ih (hblk (t + 1) (by omega)))
        _ = (B : ℝ) + ((t + 1 : ℕ) : ℝ) * B * (ε / 2) := by push_cast; ring
  have hcount_Q := hind (Q - 1); rw [show Q - 1 + 1 = Q by omega] at hcount_Q
  have hN_split : natInitialCount A N = natInitialCount A (Q * B) +
      ∑ r ∈ Finset.range (N - Q * B), A.indicator 1 (Q * B + r) := by
    rw [← natInitialCount_add_eq, Nat.add_sub_cancel' hQ_mul]
  have htail_lo : (natInitialCount A (Q * B) : ℝ) ≤ natInitialCount A N := by
    rw [hN_split]; exact_mod_cast Nat.le_add_right _ _
  have htail_hi : (natInitialCount A N : ℝ) ≤ natInitialCount A (Q * B) + B := by
    rw [hN_split]
    exact_mod_cast Nat.add_le_add_left ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℕ))
      fun r _ ↦ by by_cases hrA : Q * B + r ∈ A <;> simp [hrA]).trans (by simp; omega)) _
  have hQB_lo : ((Q - 1 : ℕ) : ℝ) * B ≤ N := by
    exact_mod_cast (Nat.mul_le_mul_right B (Nat.sub_le Q 1)).trans hQ_mul
  have hQB_hi : (N : ℝ) ≤ ((Q - 1 : ℕ) : ℝ) * B + 2 * B := by
    have : (Q - 1) * B + B = Q * B := by rw [Nat.sub_mul, Nat.one_mul]; omega
    exact_mod_cast (by omega : N ≤ (Q - 1) * B + 2 * B)
  have hN_bound : |(natInitialCount A N : ℝ) - N * (1 / 3)| ≤ 3 * B + N * (ε / 2) := by
    obtain ⟨_, _⟩ := abs_le.mp hcount_Q
    have := mul_le_mul_of_nonneg_right hQB_lo (by positivity : 0 ≤ ε / 2)
    rw [abs_le]; constructor <;> linarith
  rw [Real.dist_eq, natInitialDensity_def]
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have h6 : 6 * (B : ℝ) / ε < N := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hNN0)
  have h3B : 3 * (B : ℝ) / N < ε / 2 := by
    rw [div_lt_div_iff₀ hNr (by norm_num)]; rw [div_lt_iff₀ hε] at h6; linarith
  have hdiv : |(natInitialCount A N : ℝ) / N - 1 / 3| ≤ 3 * B / N + ε / 2 := by
    rw [show (natInitialCount A N : ℝ) / N - 1 / 3 = ((natInitialCount A N : ℝ) - N * (1 / 3)) /
      N by field_simp [hNr.ne'], abs_div, abs_of_pos hNr]
    exact (div_le_div_of_nonneg_right hN_bound hNr.le).trans_eq (by field_simp [hNr.ne'])
  linarith

/-- Asymptotic density `1 / 3` for cubefree truncated Thue–Morse morphisms `truncTM (k + 1)`. -/
theorem hasAsymptoticDensity_cubefree_truncTM_succ : HasAsymptoticDensity
    {k : ℕ | IsExtPowerFreeMorphism (ExtReal.ofReal 3) (truncTM (k + 1))} (1 / 3) := by
  have hset : {k : ℕ | IsExtPowerFreeMorphism (ExtReal.ofReal 3) (truncTM (k + 1))} =
      {k : ℕ | hc3DFA.eval (msdBits k) ∈ hc3DFA.accept} := by
    ext k; exact isCubefree_truncTM_succ_iff_hc3DFA k
  rw [hset]; exact hasAsymptoticDensity_hc3DFA_accepts

/-- Suffix-`100` remark (`arxiv3.tex:1066-1068`): every `k ≡ 4 (mod 8)` is accepted by `hc3DFA`.
-/
theorem hc3DFA_accepts_suffix_100 {k : ℕ} (hk : k % 8 = 4) :
    hc3DFA.eval (msdBits k) ∈ hc3DFA.accept := by
  set j := k / 8; have hk_eq : k = 2 * (2 * (2 * j + 1)) := by omega
  rw [hk_eq, msdBits_two_mul (by omega), msdBits_two_mul (by omega), DFA.eval, hc3DFA_start,
    DFA.evalFrom_append_singleton, DFA.evalFrom_append_singleton]
  rcases (hc3DFA_eval_two_mul_add_one j).2 with hq1 | hq3
  · rw [show hc3DFA.evalFrom 0 (msdBits (2 * j + 1)) = 1 from hq1,
      hc3DFA_step_one_false, hc3DFA_step_two_false, hc3DFA_mem_accept_iff]; exact Or.inr rfl
  · rw [show hc3DFA.evalFrom 0 (msdBits (2 * j + 1)) = 3 from hq3,
      hc3DFA_step_three_false, hc3DFA_step_two_false, hc3DFA_mem_accept_iff]; exact Or.inr rfl

/-- Deduction of Theorem `t:TMfact3free`(c) (`arxiv3.tex:1066-1069`): if `m % 8 = 5`, then
`truncTM m` is cubefree. -/
theorem isCubefree_truncTM_mod_eight_eq_five_from_automaton {m : ℕ} (hm : m % 8 = 5) :
    IsExtPowerFreeMorphism (ExtReal.ofReal 3) (truncTM m) := by
  rw [show m = (m - 1) + 1 by omega, isCubefree_truncTM_succ_iff_hc3DFA]
  exact hc3DFA_accepts_suffix_100 (by omega)

end AutomatonAndDensity

/-! ### 3. Section 4: Meleshko–Ochem–Shallit–Shan Conjecture Reduction -/

section Discussion

/-- Section 4 reduction (`arxiv3.tex:1223-1225`): the Meleshko–Ochem–Shallit–Shan conjecture for
coprime pairs `(a, b)` implies the full conjecture for all `1 ≤ a < b` with `b ≠ 2 * a`. -/
theorem meleshko_coprime_implies_all :
    InfiniteWord.MeleshkoPseudoperiodicCoprimeConjecture →
      InfiniteWord.MeleshkoPseudoperiodicConjecture := by
  intro hcop; rw [InfiniteWord.meleshkoPseudoperiodicConjecture_iff]
  rw [InfiniteWord.meleshkoPseudoperiodicCoprimeConjecture_iff] at hcop
  intro a b ha hab hne; set d := Nat.gcd a b; have hd : 0 < d := Nat.gcd_pos_of_pos_left b ha
  set a' := a / d; set b' := b / d
  have ha_eq : a' * d = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hb_eq : b' * d = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have ha' : 1 ≤ a' := Nat.one_le_iff_ne_zero.mpr (fun h0 ↦ by simp [h0] at ha_eq; omega)
  have hab' : a' < b' := (Nat.mul_lt_mul_right hd).mp (by rw [ha_eq, hb_eq]; exact hab)
  have hne' : b' ≠ 2 * a' := fun heq ↦ hne (by
    calc b = b' * d := hb_eq.symm
      _ = (2 * a') * d := by rw [heq]
      _ = 2 * a := by rw [← ha_eq]; ring)
  obtain ⟨w, hw_free, hw_pseudo⟩ := hcop a' b' ha' hab' hne' (Nat.coprime_div_gcd_div_gcd hd)
  let x : ℕ → Bool := fun n ↦ ((truncTM d).mapLetter (w (n / d)))[n % d]'(by
    rw [isUniformMorphism_truncTM d]; exact Nat.mod_lt n hd)
  refine ⟨x, ?_, ?_⟩
  · rw [InfiniteWord.isStrictPowerFreeInf_iff_forall_infPrefix] at hw_free ⊢
    intro N; set M := N / d + 1
    have hNM : N ≤ M * d := by
      have := Nat.lt_div_mul_add hd (a := N); rw [Nat.add_mul, Nat.one_mul]; exact this.le
    have hinf_eq : List.infPrefix x (M * d) = (truncTM d).expand (List.infPrefix w M) := by
      refine List.ext_getElem (by
          rw [List.length_infPrefix, (isUniformMorphism_truncTM d).length_expand,
            List.length_infPrefix, mul_comm]) fun i hi₁ hi₂ ↦ ?_
      have hi : i < M * d := by rwa [List.length_infPrefix] at hi₁
      have hget := List.getElem_subst_div_mod_of_isUniformSubst (isUniformMorphism_truncTM d)
        (List.infPrefix w M) (i := i) (by rwa [← expand_eq_subst])
      simp only [← expand_eq_subst] at hget
      rw [List.getElem_infPrefix]; simp only [hget, List.getElem_infPrefix]; rfl
    have hexp_free := isExtPowerFreeMorphism_three_plus_truncTM_walnut (by omega : 1 ≤ d)
      (List.infPrefix w M) ((isExtPowerFreeWord_plus_iff).mpr (hw_free M))
    rw [isExtPowerFreeWord_plus_iff, ← hinf_eq] at hexp_free
    exact hexp_free.of_infix (List.infPrefix_prefix_of_le (w := x) hNM).isInfix
  · rw [InfiniteWord.isPseudoperiodic_iff] at hw_pseudo ⊢; intro i
    obtain ⟨p', hp'_mem, hp'_eq⟩ := hw_pseudo (i / d)
    have hp'_cases : p' = a' ∨ p' = b' := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using hp'_mem
    refine ⟨p' * d, ?_, ?_⟩
    · rcases hp'_cases with rfl | rfl <;> [simp [ha_eq]; simp [hb_eq]]
    · dsimp only [x]; simp_rw [Nat.add_mul_div_right _ _ hd, Nat.add_mul_mod_self_right, ← hp'_eq]

end Discussion

end Papers.arxiv_2310_15064
