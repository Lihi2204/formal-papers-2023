module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Barcelo, Alexander Kozachinskiy,
   Anthony Widjaja Lin, Vladimir Podolskii, "Logical Languages Accepted by Transformer Encoders
   with Hard Attention", arXiv:2310.03817, https://arxiv.org/abs/2310.03817. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03817.Defs
public import Papers.arxiv_2310_03817.ProperSemilinearLTLCP

import Mathlib.Tactic.Linarith
import Papers.arxiv_2310_03817.Kamp
import Papers.arxiv_2310_03817.UHATExpressivity

/-!
# Examples 1 & 2 and Intended-Domain Non-Vacuity Witnesses

This module formalizes the concrete examples from `arXiv:2310.03817` and provides intended-domain
non-vacuity witnesses for the paper's core definitions and main theorems:

- **Example 1 (`main.tex:248-254`)**: `abPlusLang` (`(ab)^+`) is explicitly defined by the
  `FO(Mon)` sentence `foMon_abPlus` (`foMonLang_abPlus`) and is `UHAT`-accepted
  (`abPlus_uhat_accepted`).
- **Example 2 (`main.tex:273-280`)**: `anbnLang` (`{a^n b^n | n > 0}`) is explicitly defined by
  the `FO(Mon)` sentence `foMon_anbn` using the length-dependent unary numerical predicate
  `midNumPred` (`foMonLang_anbn`) and is `UHAT`-accepted (`anbn_uhat_accepted`).
- **Parikh-equivalence example (`main.tex:458-459`)**: `{a^n b^n | n ≥ 0}` and `(ab)^*` are
  Parikh-equivalent (`parikhEquiv_anbn_abStar`).
- **Intended-domain non-vacuity witnesses**: concrete non-degenerate witnesses inhabiting
  `IsUHATLanguage`, `IsAHATLanguage`, `IsApproxMajority`, `IsPermClosed`, and `FO(Mon)`/`LTL(Mon)`
  equivalence.

All declarations live inside `namespace Papers.arxiv_2310_03817` and are proved unconditionally
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_03817

open FirstOrder FirstOrder.Language

/-! ### 1. Helper Realization Lemmas for `FO(Mon)` -/

private theorem realize_letter {α : Type*} {w : List α} {hw : w ≠ []} {m : ℕ}
    (a : α) (x : Fin m) (xs : Fin m → Fin w.length) :
    @BoundedFormula.Realize (foMonLanguage α) (Fin w.length) (foMonStructure w hw) Empty m
        (Relations.boundedFormula₁ (L := foMonLanguage α) (FOMonRel.letter a) (.var (.inr x)))
        Empty.elim xs ↔
      w[xs x] = a := by
  change @Structure.RelMap _ _ (foMonStructure w hw) 1 (FOMonRel.letter a) _ ↔ _
  rw [foMonStructure_relMap_letter]
  rfl

private theorem realize_numPred {α : Type*} {w : List α} {hw : w ≠ []} {m : ℕ}
    (Θ : UnaryNumPred) (x : Fin m) (xs : Fin m → Fin w.length) :
    @BoundedFormula.Realize (foMonLanguage α) (Fin w.length) (foMonStructure w hw) Empty m
        (Relations.boundedFormula₁ (L := foMonLanguage α) (FOMonRel.numPred Θ) (.var (.inr x)))
        Empty.elim xs ↔
      Θ.eval w.length (List.length_pos_of_ne_nil hw) (xs x).castSucc = true := by
  change @Structure.RelMap _ _ (foMonStructure w hw) 1 (FOMonRel.numPred Θ) _ ↔ _
  rw [foMonStructure_relMap_numPred]
  rfl

private theorem realize_lt {α : Type*} {w : List α} {hw : w ≠ []} {m : ℕ}
    (x y : Fin m) (xs : Fin m → Fin w.length) :
    @BoundedFormula.Realize (foMonLanguage α) (Fin w.length) (foMonStructure w hw) Empty m
        (Relations.boundedFormula₂ (L := foMonLanguage α) FOMonRel.lt
          (.var (.inr x)) (.var (.inr y)))
        Empty.elim xs ↔
      xs x < xs y := by
  change @Structure.RelMap _ _ (foMonStructure w hw) 2 FOMonRel.lt _ ↔ _
  rw [foMonStructure_relMap_lt]
  rfl

/-! ### 2. Example 1 (`main.tex:248-254`): `(ab)^+` in `FO(Mon)` and `UHAT` -/

/-- The binary language `(ab)^+` with `a = true`, `b = false` (`main.tex:250`). -/
def abPlusLang : _root_.Language Bool :=
  { w | ∃ k : ℕ, 0 < k ∧ w = (List.replicate k [true, false]).flatten }

/-- The `FO(Mon)` sentence from Example 1 (`main.tex:251-252`) defining `(ab)^+`. -/
def foMon_abPlus : (foMonLanguage.{0, 0} Bool).Sentence :=
  let v0_1 : Fin 1 := Fin.last 0
  let v0_2 : Fin 2 := Fin.castSucc (Fin.last 0)
  let v1_2 : Fin 2 := Fin.last 1
  let v0_3 : Fin 3 := Fin.castSucc v0_2
  let v1_3 : Fin 3 := Fin.castSucc v1_2
  let v2_3 : Fin 3 := Fin.last 2
  let firstX : (foMonLanguage.{0, 0} Bool).BoundedFormula Empty 1 :=
    (∼ (Relations.boundedFormula₂ (L := foMonLanguage.{0, 0} Bool) FOMonRel.lt
      (.var (.inr v1_2)) (.var (.inr v0_2)))).all
  let lastX : (foMonLanguage.{0, 0} Bool).BoundedFormula Empty 1 :=
    (∼ (Relations.boundedFormula₂ (L := foMonLanguage.{0, 0} Bool) FOMonRel.lt
      (.var (.inr v0_2)) (.var (.inr v1_2)))).all
  let succXY : (foMonLanguage.{0, 0} Bool).BoundedFormula Empty 2 :=
    (Relations.boundedFormula₂ (L := foMonLanguage.{0, 0} Bool) FOMonRel.lt
      (.var (.inr v0_2)) (.var (.inr v1_2))) ⊓
    (∼ ((Relations.boundedFormula₂ (L := foMonLanguage.{0, 0} Bool) FOMonRel.lt
      (.var (.inr v0_3)) (.var (.inr v2_3))) ⊓
        (Relations.boundedFormula₂ (L := foMonLanguage.{0, 0} Bool) FOMonRel.lt
      (.var (.inr v2_3)) (.var (.inr v1_3))))).all
  let paX : (foMonLanguage.{0, 0} Bool).BoundedFormula Empty 1 :=
    Relations.boundedFormula₁ (L := foMonLanguage.{0, 0} Bool) (FOMonRel.letter true)
      (.var (.inr v0_1))
  let pbX : (foMonLanguage.{0, 0} Bool).BoundedFormula Empty 1 :=
    Relations.boundedFormula₁ (L := foMonLanguage.{0, 0} Bool) (FOMonRel.letter false)
      (.var (.inr v0_1))
  let paX2 : (foMonLanguage.{0, 0} Bool).BoundedFormula Empty 2 :=
    Relations.boundedFormula₁ (L := foMonLanguage.{0, 0} Bool) (FOMonRel.letter true)
      (.var (.inr v0_2))
  let pbY2 : (foMonLanguage.{0, 0} Bool).BoundedFormula Empty 2 :=
    Relations.boundedFormula₁ (L := foMonLanguage.{0, 0} Bool) (FOMonRel.letter false)
      (.var (.inr v1_2))
  (firstX ⊓ paX).ex ⊓ (lastX ⊓ pbX).ex ⊓
    (succXY ⟹ ((paX2 ⟹ pbY2) ⊓ (pbY2 ⟹ paX2))).all.all

private theorem repAB_length (k : ℕ) :
    ((List.replicate k [true, false]).flatten).length = 2 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.length_append, List.length_cons,
      List.length_nil, ih]
    omega

private theorem repAB_getElem (k : ℕ) (i : ℕ)
    (hi : i < ((List.replicate k [true, false]).flatten).length) :
    ((List.replicate k [true, false]).flatten)[i] = decide (Even i) := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append]
    rcases i with _ | _ | j
    · simp
    · simp
    · have hj : j < ((List.replicate k [true, false]).flatten).length := by
        have hlen := repAB_length (k + 1)
        have hlen' := repAB_length k
        omega
      simpa [Nat.even_add_one] using ih j hj

/-- **Example 1 (`main.tex:248-254`)**: `foMon_abPlus` defines `(ab)^+`. -/
theorem foMonLang_abPlus : foMonLang foMon_abPlus = abPlusLang := by
  ext w
  rw [mem_foMonLang_iff]
  change (∃ hw : w ≠ [], @BoundedFormula.Realize _ _ (foMonStructure w hw) _ _ foMon_abPlus
      default default) ↔ w ∈ abPlusLang
  have hreal : ∀ hw : w ≠ [],
      @BoundedFormula.Realize _ _ (foMonStructure w hw) _ _ foMon_abPlus default default ↔
        w[0]'(List.length_pos_of_ne_nil hw) = true ∧
        w[w.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hw) Nat.one_pos) = false ∧
        ∀ (i : ℕ) (hi : i + 1 < w.length),
          (w[i]'(by omega) = true ↔ w[i + 1]'hi = false) := by
    intro hw
    have hsub1 : (default : Empty → Fin w.length) = Empty.elim := Subsingleton.elim _ _
    have hsub2 : (default : Fin 0 → Fin w.length) = Fin.elim0 := Subsingleton.elim _ _
    rw [hsub1, hsub2]
    simp only [foMon_abPlus, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
      realize_lt, realize_letter, Fin.snoc_castSucc, Fin.snoc_last]
    have hn : 0 < w.length := List.length_pos_of_ne_nil hw
    constructor
    · rintro ⟨⟨⟨x0, hx0, hxa⟩, ⟨x1, hx1, hxb⟩⟩, hsucc⟩
      have hx0_eq : x0 = ⟨0, hn⟩ := by
        ext; by_contra hne
        exact hx0 ⟨0, hn⟩ (Fin.lt_def.mpr (Nat.pos_of_ne_zero hne))
      have hx1_eq : x1 = ⟨w.length - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
        ext; dsimp only; by_contra hne
        have hlt : x1.val < w.length - 1 := by have := x1.isLt; omega
        exact hx1 ⟨w.length - 1, Nat.sub_lt hn Nat.one_pos⟩ (Fin.lt_def.mpr hlt)
      refine ⟨by simpa [hx0_eq] using hxa, by simpa [hx1_eq] using hxb, fun i hi ↦ ?_⟩
      have hs := hsucc ⟨i, by omega⟩ ⟨i + 1, hi⟩
        ⟨Fin.lt_def.mpr (Nat.lt_succ_self i), fun z ⟨h1, h2⟩ ↦ by
          have h1' : i < z.val := h1
          have h2' : z.val < i + 1 := h2
          omega⟩
      exact ⟨hs.1, hs.2⟩
    · rintro ⟨h0, hlast, hstep⟩
      refine ⟨⟨⟨⟨0, hn⟩, fun y hy ↦ Nat.not_lt_zero y.val hy, h0⟩,
        ⟨⟨w.length - 1, Nat.sub_lt hn Nat.one_pos⟩, fun y hy ↦ by
          have hy' : w.length - 1 < y.val := hy
          have := y.isLt; omega, hlast⟩⟩,
        fun x y ⟨hxy, hno⟩ ↦ ?_⟩
      have hy_eq : y.val = x.val + 1 := by
        have hlt : x.val < y.val := hxy
        by_contra hne
        exact hno ⟨x.val + 1, by have := y.isLt; omega⟩
          ⟨Fin.lt_def.mpr (Nat.lt_succ_self _),
            Fin.lt_def.mpr (by change x.val + 1 < y.val; omega)⟩
      have hhi : x.val + 1 < w.length := by have := y.isLt; omega
      have hst := hstep x.val hhi
      have hyfin : y = ⟨x.val + 1, hhi⟩ := Fin.ext hy_eq
      subst hyfin
      exact ⟨hst.mp, hst.mpr⟩
  constructor
  · rintro ⟨hw, hsat⟩
    obtain ⟨h0, hlast, hstep⟩ := (hreal hw).mp hsat
    have halt : ∀ (i : ℕ) (hi : i < w.length), w[i]'hi = decide (Even i) := by
      intro i
      induction i with
      | zero => intro _; simpa using h0
      | succ i ih =>
        intro hi
        have hprev := ih (by omega)
        have hiff := hstep i hi
        by_cases he : Even i
        · have hwt : w[i]'(by omega) = true := by simpa [he] using hprev
          have hwf : w[i + 1]'hi = false := hiff.mp hwt
          have hne : ¬ Even (i + 1) := by rwa [Nat.even_add_one, not_not]
          simp [hwf, hne]
        · have hwf : w[i]'(by omega) = false := by simpa [he] using hprev
          have hwt : w[i + 1]'hi = true := by
            cases hval : w[i + 1]'hi
            · exact absurd (hiff.mpr hval) (by simp [hwf])
            · rfl
          have he' : Even (i + 1) := by rwa [Nat.even_add_one]
          simp [hwt, he']
    have hnot_even_last : ¬ Even (w.length - 1) := by
      have hl := halt (w.length - 1) (Nat.sub_lt (List.length_pos_of_ne_nil hw) Nat.one_pos)
      rw [hlast] at hl
      simpa using hl
    have heven_len : Even w.length := by
      have hn := List.length_pos_of_ne_nil hw
      have hsucc : w.length - 1 + 1 = w.length := by omega
      rw [← hsucc, Nat.even_add_one]
      exact hnot_even_last
    obtain ⟨k, hk⟩ := heven_len
    have hk_pos : 0 < k := by have := List.length_pos_of_ne_nil hw; omega
    refine ⟨k, hk_pos, ?_⟩
    apply List.ext_getElem
    · rw [repAB_length]; omega
    · intro i hi1 hi2
      rw [halt i hi1, repAB_getElem k i hi2]
  · rintro ⟨k, hk, rfl⟩
    have hw : (List.replicate k [true, false]).flatten ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      rw [repAB_length, List.length_nil] at hlen
      omega
    refine ⟨hw, (hreal hw).mpr ⟨?_, ?_, fun i hi ↦ ?_⟩⟩
    · rw [repAB_getElem k 0]; simp
    · rw [repAB_getElem k _]
      rw [repAB_length]
      have hodd : ¬ Even (2 * k - 1) := by
        rintro ⟨m, hm⟩; omega
      simp [hodd]
    · rw [repAB_getElem k i (by omega), repAB_getElem k (i + 1) hi]
      by_cases he : Even i
      · have hne : ¬ Even (i + 1) := by rwa [Nat.even_add_one, not_not]
        simp [he, hne]
      · have he' : Even (i + 1) := by rwa [Nat.even_add_one]
        simp [he, he']

/-- `(ab)^+` is accepted by an `UHAT` (Example 1 + Theorem 1). -/
theorem abPlus_uhat_accepted : IsUHATLanguage abPlusLang :=
  foMonLang_abPlus ▸ foMon_uhat_accepted foMon_abPlus

/-! ### 3. Example 2 (`main.tex:273-280`): `{a^n b^n | n > 0}` in `FO(Mon)` and `UHAT` -/

/-- The non-regular language `{a^n b^n | n > 0}` with `a = true`, `b = false` (`main.tex:274`). -/
def anbnLang : _root_.Language Bool :=
  { w | ∃ n : ℕ, 0 < n ∧ w = List.replicate n true ++ List.replicate n false }

/-- Length-dependent unary numerical predicate `θ_n(i) = 1 ↔ n even ∧ i = n / 2 - 1`
(`main.tex:275`). -/
def midNumPred : UnaryNumPred where
  eval n _ i := decide (n % 2 = 0 ∧ i.val + 1 = n / 2)

/-- The `FO(Mon)` sentence from Example 2 (`main.tex:276`) defining `{a^n b^n | n > 0}`. -/
def foMon_anbn : (foMonLanguage.{0, 0} Bool).Sentence :=
  let v0_1 : Fin 1 := Fin.last 0
  let v0_2 : Fin 2 := Fin.castSucc (Fin.last 0)
  let v1_2 : Fin 2 := Fin.last 1
  let midX : (foMonLanguage.{0, 0} Bool).BoundedFormula Empty 1 :=
    Relations.boundedFormula₁ (L := foMonLanguage.{0, 0} Bool) (FOMonRel.numPred midNumPred)
      (.var (.inr v0_1))
  let paX : (foMonLanguage.{0, 0} Bool).BoundedFormula Empty 1 :=
    Relations.boundedFormula₁ (L := foMonLanguage.{0, 0} Bool) (FOMonRel.letter true)
      (.var (.inr v0_1))
  let allBeforeA : (foMonLanguage.{0, 0} Bool).BoundedFormula Empty 1 :=
    ((Relations.boundedFormula₂ (L := foMonLanguage.{0, 0} Bool) FOMonRel.lt
      (.var (.inr v1_2)) (.var (.inr v0_2))) ⟹
      Relations.boundedFormula₁ (L := foMonLanguage.{0, 0} Bool) (FOMonRel.letter true)
        (.var (.inr v1_2))).all
  let allAfterB : (foMonLanguage.{0, 0} Bool).BoundedFormula Empty 1 :=
    ((Relations.boundedFormula₂ (L := foMonLanguage.{0, 0} Bool) FOMonRel.lt
      (.var (.inr v0_2)) (.var (.inr v1_2))) ⟹
      Relations.boundedFormula₁ (L := foMonLanguage.{0, 0} Bool) (FOMonRel.letter false)
        (.var (.inr v1_2))).all
  (midX ⊓ paX ⊓ allBeforeA ⊓ allAfterB).ex

/-- **Example 2 (`main.tex:273-280`)**: `foMon_anbn` defines `{a^n b^n | n > 0}`. -/
theorem foMonLang_anbn : foMonLang foMon_anbn = anbnLang := by
  ext w
  rw [mem_foMonLang_iff]
  change (∃ hw : w ≠ [], @BoundedFormula.Realize _ _ (foMonStructure w hw) _ _ foMon_anbn
      default default) ↔ w ∈ anbnLang
  have hreal : ∀ hw : w ≠ [],
      @BoundedFormula.Realize _ _ (foMonStructure w hw) _ _ foMon_anbn default default ↔
        ∃ x : Fin w.length,
          (w.length % 2 = 0 ∧ x.val + 1 = w.length / 2) ∧
          w[x.val] = true ∧
          (∀ y : Fin w.length, y < x → w[y.val] = true) ∧
          (∀ y : Fin w.length, x < y → w[y.val] = false) := by
    intro hw
    have hsub1 : (default : Empty → Fin w.length) = Empty.elim := Subsingleton.elim _ _
    have hsub2 : (default : Fin 0 → Fin w.length) = Fin.elim0 := Subsingleton.elim _ _
    rw [hsub1, hsub2]
    simp only [foMon_anbn, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_numPred, realize_letter,
      realize_lt, Fin.snoc_castSucc, Fin.snoc_last, midNumPred, decide_eq_true_eq,
      Fin.val_castSucc, Fin.getElem_fin]
    tauto
  constructor
  · rintro ⟨hw, hsat⟩
    obtain ⟨x, ⟨heven, hx⟩, hxa, hbefore, hafter⟩ := (hreal hw).mp hsat
    let n := w.length / 2
    have hn : 0 < n := by omega
    refine ⟨n, hn, ?_⟩
    apply List.ext_getElem
    · simp only [List.length_append, List.length_replicate, n]; omega
    · intro i hi1 hi2
      by_cases hil : i < n
      · rw [List.getElem_append_left (by simpa using hil), List.getElem_replicate]
        by_cases hieq : i = x.val
        · subst hieq; exact hxa
        · exact hbefore ⟨i, hi1⟩ (Fin.lt_def.mpr (by dsimp; omega))
      · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hil), List.getElem_replicate]
        exact hafter ⟨i, hi1⟩ (Fin.lt_def.mpr (by dsimp; omega))
  · rintro ⟨n, hn, rfl⟩
    have hw : List.replicate n true ++ List.replicate n false ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp at this
      omega
    refine ⟨hw, (hreal hw).mpr ?_⟩
    have hlen : (List.replicate n true ++ List.replicate n false).length = 2 * n := by
      simp; omega
    refine ⟨⟨n - 1, by omega⟩, ⟨by omega, by dsimp only; omega⟩, ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
    · have hylt : y.val < n := by have : y.val < n - 1 := hy; omega
      rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
    · have hyge : n ≤ y.val := by have : n - 1 < y.val := hy; omega
      rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]

/-- `{a^n b^n | n > 0}` is accepted by an `UHAT` (Example 2 + Theorem 1). -/
theorem anbn_uhat_accepted : IsUHATLanguage anbnLang :=
  foMonLang_anbn ▸ foMon_uhat_accepted foMon_anbn

/-! ### 4. Parikh-Equivalence Example (`main.tex:458-459`) and Non-Vacuity Witnesses -/

/-- The language `{a^n b^n | n ≥ 0}` with `a = true`, `b = false` (`main.tex:458`). -/
def anbnZeroLang : _root_.Language Bool :=
  { w | ∃ n : ℕ, w = List.replicate n true ++ List.replicate n false }

/-- `{a^n b^n | n ≥ 0}` and `(ab)^*` are Parikh-equivalent (`main.tex:458-459`). -/
theorem parikhEquiv_anbn_abStar :
    ParikhEquiv anbnZeroLang (KStar.kstar ({[true, false]} : _root_.Language Bool)) := by
  rw [parikhEquiv_iff]
  ext v
  simp only [mem_parikhImage_iff]
  have h1 : (∃ w, w ∈ anbnZeroLang ∧ parikhVec w = v) ↔ v true = v false := by
    constructor
    · rintro ⟨w, ⟨n, rfl⟩, rfl⟩
      simp [parikhVec_apply, List.count_replicate]
    · intro hEq
      refine ⟨List.replicate (v true) true ++ List.replicate (v true) false, ⟨v true, rfl⟩, ?_⟩
      ext b
      cases b <;> simp [parikhVec_apply, List.count_replicate, hEq]
  have h2 : (∃ w, w ∈ KStar.kstar ({[true, false]} : _root_.Language Bool) ∧
      parikhVec w = v) ↔ v true = v false := by
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [Language.mem_kstar] at hw
      obtain ⟨L, rfl, hL⟩ := hw
      have hind : ∀ M : List (List Bool), (∀ u ∈ M, u = [true, false]) →
          parikhVec M.flatten true = parikhVec M.flatten false := by
        intro M
        induction M with
        | nil => intro _; simp
        | cons u us ih =>
          intro hM
          have hu : u = [true, false] := hM u (List.mem_cons_self ..)
          have hus := ih fun x hx ↦ hM x (List.mem_cons_of_mem u hx)
          rw [List.flatten_cons, parikhVec_append, Pi.add_apply, Pi.add_apply, hu]
          have hpair : parikhVec [true, false] true = 1 ∧ parikhVec [true, false] false = 1 := by
            simp [parikhVec_apply]
          omega
      exact hind L fun u hu ↦ Set.mem_singleton_iff.mp (hL u hu)
    · intro hEq
      refine ⟨(List.replicate (v true) [true, false]).flatten, ?_, ?_⟩
      · rw [Language.mem_kstar]
        exact ⟨List.replicate (v true) [true, false], rfl, fun u hu ↦
          Set.mem_singleton_iff.mpr (List.eq_of_mem_replicate hu)⟩
      · have hcnt : ∀ k : ℕ, parikhVec ((List.replicate k [true, false]).flatten) =
            fun _ : Bool ↦ k := by
          intro k
          induction k with
          | zero => ext b; simp
          | succ k ih =>
            rw [List.replicate_succ, List.flatten_cons, parikhVec_append, ih]
            ext b; cases b <;> simp [parikhVec_apply, Nat.add_comm]
        rw [hcnt (v true)]
        ext b; cases b <;> simp [hEq]
  exact h1.trans h2.symm

/-- Non-degenerate intended-domain witness for `IsUHATLanguage`. -/
theorem witness_uhat_nontrivial :
    ∃ L : _root_.Language Bool, IsUHATLanguage L ∧ [true, false] ∈ L ∧ [true, true] ∉ L := by
  refine ⟨abPlusLang, abPlus_uhat_accepted, ⟨1, Nat.one_pos, rfl⟩, ?_⟩
  rintro ⟨k, hk, h⟩
  have hlen := congrArg List.length h
  rw [repAB_length] at hlen
  have hk1 : k = 1 := by simp at hlen; omega
  subst hk1
  simp at h

/-- Non-degenerate intended-domain witness for `IsAHATLanguage`. -/
theorem witness_ahat_nontrivial :
    ∃ L : _root_.Language Bool,
      IsAHATLanguage L ∧ [true, true, false] ∈ L ∧ [true, false, false] ∉ L := by
  refine ⟨majorityLang, majority_ahat_accepted, ?_, ?_⟩
  · rw [mem_majorityLang_iff]; simp
  · rw [mem_majorityLang_iff]; simp

/-- Non-degenerate intended-domain witness for `IsApproxMajority` (`majorityLang`). -/
theorem witness_approxMajority_nontrivial :
    IsApproxMajority majorityLang ∧
    [true, true, false] ∈ majorityLang ∧ [true, false, false] ∉ majorityLang := by
  refine ⟨isApproxMajority_iff.mpr fun w hw ↦
      ⟨fun hge ↦ mem_majorityLang_iff.mpr ⟨hw, by have := List.length_pos_of_ne_nil hw; omega⟩,
       fun hle hmem ↦ by have := (mem_majorityLang_iff.mp hmem).2; omega⟩,
    mem_majorityLang_iff.mpr (by simp),
    fun h ↦ by have := (mem_majorityLang_iff.mp h).2; simp at this⟩

/-- Non-degenerate intended-domain witness for `IsPermClosed` (`parityLang`). -/
theorem witness_permClosed_nontrivial :
    IsPermClosed parityLang ∧
    [true, true, false] ∈ parityLang ∧ [true, false, false] ∉ parityLang := by
  refine ⟨isPermClosed_parityLang, mem_parityLang_iff.mpr (by simp),
    fun h ↦ by have := (mem_parityLang_iff.mp h).2; simp at this⟩

/-- Non-degenerate intended-domain witness for `FO(Mon)`/`LTL(Mon)` equivalence (Proposition 2). -/
theorem witness_foMon_ltlMon_nontrivial :
    ∃ (φ : (foMonLanguage.{0, 0} Bool).Sentence) (ψ : LTLMon Bool),
      foMonLang φ = ψ.lang ∧
      [true, false, true, false] ∈ foMonLang φ ∧ [true, true] ∉ foMonLang φ := by
  obtain ⟨ψ, hψ⟩ := foMon_to_ltlMon foMon_abPlus
  refine ⟨foMon_abPlus, ψ, hψ, ?_, ?_⟩
  · rw [foMonLang_abPlus]; exact ⟨2, by omega, rfl⟩
  · rw [foMonLang_abPlus]
    rintro ⟨k, hk, h⟩
    have hlen := congrArg List.length h
    rw [repAB_length] at hlen
    have hk1 : k = 1 := by simp at hlen; omega
    subst hk1
    simp at h

end Papers.arxiv_2310_03817
