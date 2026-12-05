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

import CslibFrontier.Logics.FirstOrder.EhrenfeuchtFraisse.Basic
import CslibFrontier.Logics.SecondOrder.WordMSO.Composition
import CslibFrontier.Logics.SecondOrder.WordMSO.FirstOrder
import Papers.arxiv_2310_03817.Wilke
import Papers.arxiv_2310_03817.WilkeBlocks
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Kamp's Theorem with Unary Numerical Predicates (`FO(Mon) = LTL(Mon)`, Proposition 2)

This module proves unconditionally under standard Lean axioms Proposition 2 (`\label{kamp}`,
`main.tex:346-348`) of `arXiv:2310.03817`:

- `foMon_to_ltlMon` and `ltlMon_to_foMon`: mutual translations between `FO(Mon)` and `LTL(Mon)`.
- `foMon_iff_ltlMon`: Proposition 2: over every finite alphabet `α`, a language
  `L ⊆ α^+` is definable in `FO(Mon)` iff it is definable in `LTL(Mon)`.

All declarations live inside `namespace Papers.arxiv_2310_03817`.
-/

public section

namespace Papers.arxiv_2310_03817

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Logic.WordMSO

/-! ### 1. Aperiodicity of `wordCon α n` via Ehrenfeucht–Fraïssé Composition -/

/-- `k`-fold concatenation `u^k` of a word `u : List α`. -/
private def repWord {α : Type*} (k : ℕ) (u : List α) : List α :=
  (List.replicate k u).flatten

private theorem repWord_zero {α : Type*} (u : List α) : repWord 0 u = [] := rfl

private theorem repWord_succ {α : Type*} (k : ℕ) (u : List α) :
    repWord (k + 1) u = u ++ repWord k u := by
  simp [repWord, List.replicate_succ]

private theorem repWord_add {α : Type*} (a b : ℕ) (u : List α) :
    repWord (a + b) u = repWord a u ++ repWord b u := by
  induction a with
  | zero => simp [repWord]
  | succ a ih => rw [Nat.succ_add, repWord_succ, repWord_succ, ih, List.append_assoc]

private theorem repWord_length {α : Type*} (k : ℕ) (u : List α) :
    (repWord k u).length = k * u.length := by
  induction k with
  | zero => simp [repWord]
  | succ k ih => rw [repWord_succ, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

/-- Decomposition of `repWord k u` around an arbitrary position `i < (repWord k u).length`. -/
private theorem repWord_split_at {α : Type*} {k : ℕ} {u : List α}
    (i : Fin (repWord k u).length) :
    ∃ (r : ℕ) (o : Fin u.length),
      r < k ∧ i.val = r * u.length + o.val ∧
      repWord k u =
        (repWord r u ++ u.take o.val) ++ u[o] :: (u.drop (o.val + 1) ++ repWord (k - 1 - r) u) := by
  have hu_pos : 0 < u.length := by
    by_contra h
    have hu0 : u.length = 0 := by omega
    have hi : i.val < k * u.length := repWord_length k u ▸ i.isLt
    rw [hu0, mul_zero] at hi
    omega
  let r := i.val / u.length
  let o : Fin u.length := ⟨i.val % u.length, Nat.mod_lt _ hu_pos⟩
  have hrk : r < k := by
    have hi : i.val < k * u.length := repWord_length k u ▸ i.isLt
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hio : i.val = r * u.length + o.val := by
    dsimp [r, o]
    have := Nat.div_add_mod i.val u.length
    linarith [mul_comm u.length (i.val / u.length)]
  have hksplit : k = r + (1 + (k - 1 - r)) := by omega
  have husplit : u = u.take o.val ++ u[o] :: u.drop (o.val + 1) := by
    have h1 := (List.take_append_drop o.val u).symm
    rwa [List.drop_eq_getElem_cons o.isLt] at h1
  refine ⟨r, o, hrk, hio, ?_⟩
  calc repWord k u
      = repWord (r + (1 + (k - 1 - r))) u := by rw [← hksplit]
    _ = repWord r u ++ (u ++ repWord (k - 1 - r) u) := by
        rw [repWord_add, repWord_add, repWord_succ, repWord_zero, List.append_nil]
    _ = repWord r u ++ ((u.take o.val ++ u[o] :: u.drop (o.val + 1)) ++
          repWord (k - 1 - r) u) := by
        congr 1; congr 1
    _ = (repWord r u ++ u.take o.val) ++ u[o] :: (u.drop (o.val + 1) ++
          repWord (k - 1 - r) u) := by
        simp only [List.append_assoc, List.cons_append]

/-- Duplicator wins the `n`-round EF game between `u^p` and `u^q` whenever `p, q ≥ 2^n - 1`. -/
private theorem wordDuplicatorWins_repWord {α : Type*} :
    ∀ (n : ℕ) (u : List α) (p q : ℕ), 2 ^ n - 1 ≤ p → 2 ^ n - 1 ≤ q →
      WordDuplicatorWins n (repWord p u) (repWord q u) Fin.elim0 Fin.elim0 := by
  intro n
  induction n with
  | zero =>
    intro u p q _ _
    rw [WordDuplicatorWins.zero_iff, wordStructure.partialIso_iff]
    exact ⟨fun i _ ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    intro u p q hp hq
    have hpow : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      rw [pow_succ']
      omega
    have hp' : 2 * (2 ^ n - 1) + 1 ≤ p := by omega
    have hq' : 2 * (2 ^ n - 1) + 1 ≤ q := by omega
    have hstep : ∀ (p₁ q₁ : ℕ), 2 * (2 ^ n - 1) + 1 ≤ p₁ → 2 * (2 ^ n - 1) + 1 ≤ q₁ →
        ∀ i : Fin (repWord p₁ u).length,
          ∃ j : Fin (repWord q₁ u).length,
            WordDuplicatorWins n (repWord p₁ u) (repWord q₁ u) (Fin.snoc Fin.elim0 i)
              (Fin.snoc Fin.elim0 j) := by
      intro p₁ q₁ hp₁ hq₁ i
      obtain ⟨r, o, hrp, hio, hsplit_p⟩ := repWord_split_at i
      let f := 2 ^ n - 1
      have hchoose : ∃ r' : ℕ, r' < q₁ ∧
          WordDuplicatorWins n (repWord r u) (repWord r' u) Fin.elim0 Fin.elim0 ∧
          WordDuplicatorWins n (repWord (p₁ - 1 - r) u) (repWord (q₁ - 1 - r') u)
            Fin.elim0 Fin.elim0 := by
        by_cases hr1 : r < f
        · refine ⟨r, by omega, WordDuplicatorWins.refl n _ Fin.elim0,
            ih u _ _ (by omega) (by omega)⟩
        · by_cases hr2 : p₁ - 1 - r < f
          · refine ⟨q₁ - 1 - (p₁ - 1 - r), by omega, ih u _ _ (by omega) (by omega), ?_⟩
            have heq : q₁ - 1 - (q₁ - 1 - (p₁ - 1 - r)) = p₁ - 1 - r := by omega
            rw [heq]
            exact WordDuplicatorWins.refl n _ Fin.elim0
          · exact ⟨f, by omega, ih u _ _ (by omega) (by omega), ih u _ _ (by omega) (by omega)⟩
      obtain ⟨r', hr'q, hleft, hright⟩ := hchoose
      have hqsplit : q₁ = r' + (1 + (q₁ - 1 - r')) := by omega
      have husplit : u = u.take o.val ++ u[o] :: u.drop (o.val + 1) := by
        have h1 := (List.take_append_drop o.val u).symm
        rwa [List.drop_eq_getElem_cons o.isLt] at h1
      have hsplit_q : repWord q₁ u =
          (repWord r' u ++ u.take o.val) ++
            u[o] :: (u.drop (o.val + 1) ++ repWord (q₁ - 1 - r') u) := by
        calc repWord q₁ u
            = repWord (r' + (1 + (q₁ - 1 - r'))) u := by rw [← hqsplit]
          _ = repWord r' u ++ (u ++ repWord (q₁ - 1 - r') u) := by
              rw [repWord_add, repWord_add, repWord_succ, repWord_zero, List.append_nil]
          _ = repWord r' u ++ ((u.take o.val ++ u[o] :: u.drop (o.val + 1)) ++
                repWord (q₁ - 1 - r') u) := by
              congr 1; congr 1
          _ = (repWord r' u ++ u.take o.val) ++
                u[o] :: (u.drop (o.val + 1) ++ repWord (q₁ - 1 - r') u) := by
              simp only [List.append_assoc, List.cons_append]
      have hL : WordDuplicatorWins n (repWord r u ++ u.take o.val)
          (repWord r' u ++ u.take o.val) Fin.elim0 Fin.elim0 :=
        hleft.append_elim0 (WordDuplicatorWins.refl n _ Fin.elim0)
      have hR : WordDuplicatorWins n (u.drop (o.val + 1) ++ repWord (p₁ - 1 - r) u)
          (u.drop (o.val + 1) ++ repWord (q₁ - 1 - r') u) Fin.elim0 Fin.elim0 :=
        (WordDuplicatorWins.refl n _ Fin.elim0).append_elim0 hright
      have hmid := WordDuplicatorWins.append_cons u[o] hL hR
      have hlenL : (repWord r u ++ u.take o.val).length = i.val := by
        rw [List.length_append, repWord_length, List.length_take, Nat.min_eq_left (le_of_lt o.isLt)]
        exact hio.symm
      have hj_lt : (repWord r' u ++ u.take o.val).length < (repWord q₁ u).length := by
        rw [List.length_append, repWord_length, List.length_take, Nat.min_eq_left (le_of_lt o.isLt),
          repWord_length]
        have h1 : (r' + 1) * u.length ≤ q₁ * u.length := Nat.mul_le_mul_right _ (by omega)
        have h2 : o.val < u.length := o.isLt
        rw [Nat.add_mul, one_mul] at h1
        omega
      let j : Fin (repWord q₁ u).length := ⟨(repWord r' u ++ u.take o.val).length, hj_lt⟩
      refine ⟨j, ?_⟩
      -- Transport `hmid` along `hsplit_p` and `hsplit_q`
      have htrans : ∀ {w₁ w₂ w₁' w₂' : List α} (hw₁ : w₁ = w₁') (hw₂ : w₂ = w₂')
          (a₁ : Fin 1 → Fin w₁.length) (b₁ : Fin 1 → Fin w₂.length)
          (a₂ : Fin 1 → Fin w₁'.length) (b₂ : Fin 1 → Fin w₂'.length),
          (∀ k, (a₁ k).val = (a₂ k).val) → (∀ k, (b₁ k).val = (b₂ k).val) →
          WordDuplicatorWins n w₁ w₂ a₁ b₁ → WordDuplicatorWins n w₁' w₂' a₂ b₂ := by
        intro w₁ w₂ w₁' w₂' hw₁ hw₂ a₁ b₁ a₂ b₂ ha hb hW
        subst hw₁ hw₂
        have ha' : a₁ = a₂ := funext fun k ↦ Fin.ext (ha k)
        have hb' : b₁ = b₂ := funext fun k ↦ Fin.ext (hb k)
        rwa [← ha', ← hb']
      refine htrans hsplit_p.symm hsplit_q.symm _ _ _ _ ?_ ?_ hmid
      · intro k; fin_cases k; simpa [Fin.snoc] using hlenL
      · intro k; fin_cases k; simp [Fin.snoc, j]
    rw [WordDuplicatorWins.succ_iff]
    exact ⟨wordStructure.partialIso_iff.mpr ⟨fun i _ ↦ i.elim0, fun i ↦ i.elim0⟩,
      fun i ↦ hstep p q hp' hq' i,
      fun j ↦ (hstep q p hq' hp' j).imp fun i hi ↦ hi.symm⟩

/-- For every `α` and quantifier rank `n`, the quotient monoid `(wordCon α n).Quotient` is
aperiodic (`x ^ (2^n + 2) = x ^ (2^n + 1)`). -/
private theorem wordCon_aperiodic (α : Type*) (n : ℕ) :
    IsAperiodicSemigroup (wordCon α n).Quotient := by
  rw [isAperiodicSemigroup_iff]
  refine ⟨2 ^ n, fun q ↦ ?_⟩
  induction q using Quotient.ind with
  | _ u =>
    have hspow_mk : ∀ (k : ℕ) (w : FreeMonoid α),
        spow ((wordCon α n).mk' w) k =
          (wordCon α n).mk' (FreeMonoid.ofList (repWord (k + 1) w.toList)) := by
      intro k w
      induction k with
      | zero =>
        simp [spow_zero, repWord]
      | succ k ih =>
        rw [spow_succ, ih, ← map_mul]
        congr 1
        have htoList : (FreeMonoid.ofList (repWord (k + 1) w.toList) * w).toList =
            (FreeMonoid.ofList (repWord (k + 2) w.toList)).toList := by
          rw [FreeMonoid.toList_mul, FreeMonoid.toList_ofList, FreeMonoid.toList_ofList,
            show k + 2 = (k + 1) + 1 from rfl, repWord_add (k + 1) 1, repWord_succ 0,
            repWord_zero, List.append_nil]
        exact (FreeMonoid.ofList_toList _).symm.trans
          ((congrArg FreeMonoid.ofList htoList).trans (FreeMonoid.ofList_toList _))
    change spow ((wordCon α n).mk' u) (2 ^ n + 1) = spow ((wordCon α n).mk' u) (2 ^ n)
    rw [hspow_mk (2 ^ n + 1) u, hspow_mk (2 ^ n) u]
    apply (Con.eq (wordCon α n)).mpr
    rw [wordCon_iff, FreeMonoid.toList_ofList, FreeMonoid.toList_ofList]
    exact wordDuplicatorWins_repWord n u.toList (2 ^ n + 2) (2 ^ n + 1)
      ((Nat.sub_le _ _).trans (Nat.le_add_right _ _))
      ((Nat.sub_le _ _).trans (Nat.le_add_right _ _))

/-! ### 2. Kamp's Theorem for Pure `WordFO` (`FO → LTL`) -/

/-- **Kamp's Theorem (forward direction for pure `FO`)**: every first-order sentence over
`wordLanguage α` (finite `α`) is equivalent on nonempty words to a pure `LTLMon α` formula. -/
private theorem wordFO_to_pure_ltl {α : Type*} [Finite α]
    (φ : (wordLanguage α).Sentence) :
    ∃ ψ : LTLMon α, ψ.IsPure ∧
      ∀ (w : List α), w ≠ [] → (w ∈ WordFO.language φ ↔ w ∈ ψ.lang) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let n := FO.quantifierRank φ
  let Q := (wordCon α n).Quotient
  let _ : Fintype Q := Fintype.ofFinite Q
  let h : α → Q := fun a ↦ (wordCon α n).mk' (FreeMonoid.of a)
  have heval : ∀ (w : List α) (hw : w ≠ []),
      evalSemigroup h w hw = (wordCon α n).mk' (FreeMonoid.ofList w) := by
    intro w hw
    induction w with
    | nil => exact absurd rfl hw
    | cons a ws ih =>
      cases ws with
      | nil =>
        rw [evalSemigroup_singleton]
        rfl
      | cons b bs =>
        have hbs : b :: bs ≠ [] := List.cons_ne_nil _ _
        rw [evalSemigroup_cons h a hbs, ih hbs, ← map_mul]
        rfl
  have haper : IsAperiodicSemigroup Q := wordCon_aperiodic α n
  have hwilke : ∀ q : Q, ∃ θ : LTLMon α, θ.IsPure ∧
      ∀ (w : List α) (hw : w ≠ []),
        LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ θ ↔ evalSemigroup h w hw = q :=
    fun q ↦ wilke_aperiodic_monoid haper h q
  choose θ hθ_pure hθ_sat using hwilke
  let acc : Finset Q := Finset.univ.filter fun q ↦
    ∃ u ∈ WordFO.language φ, (wordCon α n).mk' (FreeMonoid.ofList u) = q
  let ψ : LTLMon α := LTLMon.bigOr (acc.toList.map θ)
  refine ⟨ψ, LTLMon.isPure_bigOr fun f hf ↦ by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hf; exact hθ_pure q, fun w hw ↦ ?_⟩
  rw [mem_ltlMonLang_iff]
  constructor
  · intro hwφ
    refine ⟨hw, ?_⟩
    simp only [ψ, LTLMon.sat_bigOr, List.mem_map, Finset.mem_toList, acc, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨_, ⟨(wordCon α n).mk' (FreeMonoid.ofList w), ⟨w, hwφ, rfl⟩, rfl⟩,
      (hθ_sat _ w hw).mpr (heval w hw)⟩
  · rintro ⟨_, hsat⟩
    simp only [ψ, LTLMon.sat_bigOr, List.mem_map, Finset.mem_toList, acc, Finset.mem_filter,
      Finset.mem_univ, true_and] at hsat
    rcases hsat with ⟨_, ⟨q, ⟨u, huφ, huq⟩, rfl⟩, hsat⟩
    have hwq : (wordCon α n).mk' (FreeMonoid.ofList w) = q := by
      rw [← heval w hw]
      exact (hθ_sat q w hw).mp hsat
    have hcon : wordCon α n (FreeMonoid.ofList u) (FreeMonoid.ofList w) :=
      (Con.eq (wordCon α n)).mp (huq.trans hwq.symm)
    exact (mem_language_iff_of_wordCon hcon le_rfl).mp huφ

/-! ### 3. Proposition 2 (`\label{kamp}`, `main.tex:382-383`): `FO(Mon) = LTL(Mon)` -/

/-- Collect all `UnaryNumPred` symbols occurring in a `BoundedFormula` over `foMonLanguage α`. -/
private def collectPreds {α : Type*} :
    {m : ℕ} → (foMonLanguage α).BoundedFormula Empty m → List UnaryNumPred
  | _, .falsum => []
  | _, .equal _ _ => []
  | _, .rel R _ =>
      match R with
      | .lt => []
      | .letter _ => []
      | .numPred Θ => [Θ]
  | _, .imp φ ψ => collectPreds φ ++ collectPreds ψ
  | _, .all φ => collectPreds φ

/-- Extract the bound-variable index of a term in `foMonLanguage α` (no function symbols or free
variables). -/
private def foMonTermIdx {α : Type*} {m : ℕ} : (foMonLanguage α).Term (Empty ⊕ Fin m) → Fin m
  | .var (.inl e) => e.elim
  | .var (.inr i) => i
  | .func f _ => f.elim

private theorem realize_foMonTermIdx {α M : Type*} [S : (foMonLanguage α).Structure M] {m : ℕ}
    (t : (foMonLanguage α).Term (Empty ⊕ Fin m)) (xs : Fin m → M) :
    t.realize (Sum.elim Empty.elim xs) = xs (foMonTermIdx t) := by
  cases t with
  | var s =>
    cases s with
    | inl e => exact e.elim
    | inr i => rfl
  | func f _ => exact f.elim

/-- Finite disjunction of `BoundedFormula`s. -/
private def foBigOr {L : FirstOrder.Language} {m : ℕ} :
    List (L.BoundedFormula Empty m) → L.BoundedFormula Empty m
  | [] => ⊥
  | φ :: fs => φ ⊔ foBigOr fs

private theorem realize_foBigOr {L : FirstOrder.Language} {M : Type*} [L.Structure M] {m : ℕ}
    (fs : List (L.BoundedFormula Empty m)) (v : Empty → M) (xs : Fin m → M) :
    (foBigOr fs).Realize v xs ↔ ∃ φ ∈ fs, φ.Realize v xs := by
  induction fs with
  | nil => simp [foBigOr]
  | cons φ fs ih => simp [foBigOr, ih]

/-- Translate an `FO(Mon)` bounded formula into a pure `wordLanguage (α × (Fin k → Bool))` bounded
formula over the predicate-annotated alphabet. -/
private noncomputable def foMonToWordFO {α : Type*} [Fintype α] (Ps : List UnaryNumPred) :
    {m : ℕ} → (φ : (foMonLanguage α).BoundedFormula Empty m) →
    (∀ Θ ∈ collectPreds φ, Θ ∈ Ps) →
    (wordLanguage (α × (Fin Ps.length → Bool))).BoundedFormula Empty m
  | _, .falsum, _ => ⊥
  | _, .equal t₁ t₂, _ =>
      .equal (.var (.inr (foMonTermIdx t₁))) (.var (.inr (foMonTermIdx t₂)))
  | _, .rel .lt ts, _ =>
      wordLanguage.ltSymb.boundedFormula₂ (.var (.inr (foMonTermIdx (ts 0))))
        (.var (.inr (foMonTermIdx (ts 1))))
  | _, .rel (.letter a) ts, _ =>
      foBigOr (Finset.univ.toList.map fun b : Fin Ps.length → Bool ↦
        (wordLanguage.letterSymb (a, b)).boundedFormula₁ (.var (.inr (foMonTermIdx (ts 0)))))
  | _, .rel (.numPred Θ) ts, hPs => by
      classical
      have hΘ : Θ ∈ Ps := hPs Θ (by simp [collectPreds])
      have hex := List.mem_iff_getElem.mp hΘ
      let k : Fin Ps.length := ⟨hex.choose, hex.choose_spec.1⟩
      exact foBigOr ((Finset.univ.filter fun p : α × (Fin Ps.length → Bool) ↦
        p.2 k = true).toList.map fun p ↦
        (wordLanguage.letterSymb p).boundedFormula₁ (.var (.inr (foMonTermIdx (ts 0)))))
  | _, .imp φ ψ, hPs =>
      foMonToWordFO Ps φ (fun Θ hΘ ↦ hPs Θ (List.mem_append_left _ hΘ)) ⟹
      foMonToWordFO Ps ψ (fun Θ hΘ ↦ hPs Θ (List.mem_append_right _ hΘ))
  | _, .all φ, hPs => (foMonToWordFO Ps φ hPs).all

/-- Annotate each position `i` of a nonempty word `w : List α` with the truth vector of `Ps`. -/
private def annotateWord {α : Type*} (Ps : List UnaryNumPred) (w : List α) (hw : w ≠ []) :
    List (α × (Fin Ps.length → Bool)) :=
  List.ofFn fun i : Fin w.length ↦
    (w[i], fun k : Fin Ps.length ↦ Ps[k].eval w.length (List.length_pos_of_ne_nil hw) i.castSucc)

private theorem annotateWord_length {α : Type*} (Ps : List UnaryNumPred) (w : List α)
    (hw : w ≠ []) : (annotateWord Ps w hw).length = w.length :=
  List.length_ofFn

private theorem annotateWord_getElem {α : Type*} (Ps : List UnaryNumPred) (w : List α)
    (hw : w ≠ []) (i : Fin w.length) :
    (annotateWord Ps w hw)[Fin.cast (annotateWord_length Ps w hw).symm i] =
      (w[i], fun k : Fin Ps.length ↦
        Ps[k].eval w.length (List.length_pos_of_ne_nil hw) i.castSucc) := by
  simp only [annotateWord, Fin.getElem_fin, List.getElem_ofFn]
  rfl

private theorem realize_foMonToWordFO {α : Type*} [Fintype α] (Ps : List UnaryNumPred)
    (w : List α) (hw : w ≠ []) :
    ∀ {m : ℕ} (φ : (foMonLanguage α).BoundedFormula Empty m)
      (hPs : ∀ Θ ∈ collectPreds φ, Θ ∈ Ps) (xs : Fin m → Fin w.length),
      @BoundedFormula.Realize (foMonLanguage α) (Fin w.length) (foMonStructure w hw) Empty m
          φ Empty.elim xs ↔
        @BoundedFormula.Realize (wordLanguage (α × (Fin Ps.length → Bool)))
          (Fin (annotateWord Ps w hw).length) (wordStructure (annotateWord Ps w hw)) Empty m
          (foMonToWordFO Ps φ hPs) Empty.elim
          (Fin.cast (annotateWord_length Ps w hw).symm ∘ xs) := by
  intro m φ
  induction φ with
  | falsum => intro _ _; rfl
  | equal t₁ t₂ =>
    intro _ xs
    let _ := foMonStructure w hw
    let _ := wordStructure (annotateWord Ps w hw)
    change (t₁.realize (Sum.elim Empty.elim xs) = t₂.realize (Sum.elim Empty.elim xs)) ↔
      (Term.var (Sum.inr (foMonTermIdx t₁))).realize
          (Sum.elim Empty.elim (Fin.cast (annotateWord_length Ps w hw).symm ∘ xs)) =
        (Term.var (Sum.inr (foMonTermIdx t₂))).realize
          (Sum.elim Empty.elim (Fin.cast (annotateWord_length Ps w hw).symm ∘ xs))
    simp only [realize_foMonTermIdx, Term.realize_var, Sum.elim_inr, Function.comp_apply]
    exact ⟨congrArg _, fun h ↦ Fin.cast_injective _ h⟩
  | rel R ts =>
    intro hPs xs
    cases R with
    | lt =>
      let _ := foMonStructure w hw
      let _ := wordStructure (annotateWord Ps w hw)
      change (@Structure.RelMap _ _ (foMonStructure w hw) 2 FOMonRel.lt
        fun i ↦ (ts i).realize (Sum.elim Empty.elim xs)) ↔ _
      rw [foMonStructure_relMap_lt]
      simp only [foMonToWordFO, BoundedFormula.realize_rel₂, realize_foMonTermIdx,
        Term.realize_var, Sum.elim_inr, Function.comp_apply, wordStructure.relMap_ltSymb,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.lt_def,
        Fin.val_cast]
    | letter a =>
      let _ := foMonStructure w hw
      let _ := wordStructure (annotateWord Ps w hw)
      change (@Structure.RelMap _ _ (foMonStructure w hw) 1 (FOMonRel.letter a)
        fun i ↦ (ts i).realize (Sum.elim Empty.elim xs)) ↔ _
      rw [foMonStructure_relMap_letter]
      simp only [foMonToWordFO, realize_foMonTermIdx, realize_foBigOr, List.mem_map,
        Finset.mem_toList, Finset.mem_univ, true_and, exists_exists_eq_and,
        BoundedFormula.realize_rel₁, Term.realize_var, Sum.elim_inr, Function.comp_apply,
        wordStructure.relMap_letterSymb, Matrix.cons_val_zero, annotateWord_getElem]
      constructor
      · intro h; exact ⟨_, Prod.ext h rfl⟩
      · rintro ⟨_, h⟩; exact congrArg Prod.fst h
    | numPred Θ =>
      let _ := foMonStructure w hw
      let _ := wordStructure (annotateWord Ps w hw)
      have hΘ : Θ ∈ Ps := hPs Θ (by simp [collectPreds])
      have hex := List.mem_iff_getElem.mp hΘ
      have hkeq : Ps[hex.choose]'hex.choose_spec.1 = Θ := hex.choose_spec.2
      change (@Structure.RelMap _ _ (foMonStructure w hw) 1 (FOMonRel.numPred Θ)
        fun i ↦ (ts i).realize (Sum.elim Empty.elim xs)) ↔ _
      rw [foMonStructure_relMap_numPred]
      simp only [foMonToWordFO, realize_foMonTermIdx, realize_foBigOr, List.mem_map,
        Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, exists_exists_and_eq_and,
        BoundedFormula.realize_rel₁, Term.realize_var, Sum.elim_inr, Function.comp_apply,
        wordStructure.relMap_letterSymb, Matrix.cons_val_zero, annotateWord_getElem]
      constructor
      · intro h
        refine ⟨(w[xs (foMonTermIdx (ts 0))],
          fun k : Fin Ps.length ↦ Ps[k].eval w.length (List.length_pos_of_ne_nil hw)
            (xs (foMonTermIdx (ts 0))).castSucc), ?_, rfl⟩
        simpa [hkeq] using h
      · rintro ⟨p, hp, hpeq⟩
        have h2 := congrArg (fun q ↦ q.2 ⟨(List.mem_iff_getElem.mp hΘ).choose,
          (List.mem_iff_getElem.mp hΘ).choose_spec.1⟩) hpeq
        simpa [hkeq, hp] using h2
  | imp φ ψ ih₁ ih₂ =>
    intro hPs xs
    simp only [foMonToWordFO, BoundedFormula.realize_imp,
      ih₁ (fun Θ hΘ ↦ hPs Θ (List.mem_append_left _ hΘ)) xs,
      ih₂ (fun Θ hΘ ↦ hPs Θ (List.mem_append_right _ hΘ)) xs]
  | all φ ih =>
    intro hPs xs
    simp only [foMonToWordFO, BoundedFormula.realize_all]
    constructor
    · intro hall y
      let x : Fin w.length := Fin.cast (annotateWord_length Ps w hw) y
      have hsnoc : Fin.snoc (Fin.cast (annotateWord_length Ps w hw).symm ∘ xs) y =
          Fin.cast (annotateWord_length Ps w hw).symm ∘ Fin.snoc xs x := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [x]
        · simp
      rw [hsnoc]
      exact (ih hPs (Fin.snoc xs x)).mp (hall x)
    · intro hall x
      have hsnoc : Fin.cast (annotateWord_length Ps w hw).symm ∘ Fin.snoc xs x =
          Fin.snoc (Fin.cast (annotateWord_length Ps w hw).symm ∘ xs)
            (Fin.cast (annotateWord_length Ps w hw).symm x) := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp
        · simp
      exact (ih hPs (Fin.snoc xs x)).mpr
        (hsnoc ▸ hall (Fin.cast (annotateWord_length Ps w hw).symm x))

/-- Expand a pure `LTLMon (α × (Fin Ps.length → Bool))` formula back into `LTLMon α` by replacing
annotated letters with letter + predicate conjunctions. -/
private def expandAnnLTL {α : Type*} (Ps : List UnaryNumPred) :
    LTLMon (α × (Fin Ps.length → Bool)) → LTLMon α
  | .letter p =>
      lAnd (.letter p.1)
        (LTLMon.bigAnd ((List.finRange Ps.length).map fun k ↦
          if p.2 k then .numPred Ps[k] else .not (.numPred Ps[k])))
  | .numPred Θ => .numPred Θ
  | .bot => .bot
  | .not φ => .not (expandAnnLTL Ps φ)
  | .or φ ψ => .or (expandAnnLTL Ps φ) (expandAnnLTL Ps ψ)
  | .next φ => .next (expandAnnLTL Ps φ)
  | .untilOp φ ψ => .untilOp (expandAnnLTL Ps φ) (expandAnnLTL Ps ψ)

private theorem sat_expandAnnLTL {α : Type*} (Ps : List UnaryNumPred) (w : List α) (hw : w ≠ []) :
    ∀ (φ : LTLMon (α × (Fin Ps.length → Bool))), φ.IsPure →
      ∀ (i : Fin w.length),
        LTLMon.Sat w hw i (expandAnnLTL Ps φ) ↔
          LTLMon.Sat (annotateWord Ps w hw) (by
              intro hnil
              have := congrArg List.length hnil
              rw [annotateWord_length] at this
              exact hw (List.eq_nil_of_length_eq_zero this))
            (Fin.cast (annotateWord_length Ps w hw).symm i) φ := by
  have hw' : annotateWord Ps w hw ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    rw [annotateWord_length] at this
    exact hw (List.eq_nil_of_length_eq_zero this)
  intro φ hp
  induction φ with
  | letter p =>
    intro i
    simp only [expandAnnLTL, sat_lAnd, LTLMon.sat_letter, LTLMon.sat_bigAnd, List.mem_map,
      List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
      annotateWord_getElem]
    constructor
    · rintro ⟨h1, h2⟩
      refine Prod.ext h1 (funext fun k ↦ ?_)
      have hk := h2 k
      cases hpk : p.2 k
      · simp only [hpk, Bool.false_eq_true, ↓reduceIte, LTLMon.sat_not, LTLMon.sat_numPred] at hk
        exact Bool.eq_false_iff.mpr hk
      · simp only [hpk, ↓reduceIte, LTLMon.sat_numPred] at hk
        exact hk
    · intro heq
      refine ⟨congrArg Prod.fst heq, fun k ↦ ?_⟩
      have hk := congrFun (congrArg Prod.snd heq) k
      dsimp only at hk
      cases hpk : p.2 k
      · simp only [Bool.false_eq_true, ↓reduceIte, LTLMon.sat_not, LTLMon.sat_numPred]
        rw [hk, hpk]; exact Bool.false_ne_true
      · simp only [↓reduceIte, LTLMon.sat_numPred]
        rw [hk, hpk]
  | numPred _ => exact False.elim hp
  | bot => intros; simp [expandAnnLTL]
  | not φ ih => intro i; simp [expandAnnLTL, ih hp i]
  | or φ ψ ih₁ ih₂ => intro i; simp [expandAnnLTL, ih₁ hp.1 i, ih₂ hp.2 i]
  | next φ ih =>
    intro i
    simp only [expandAnnLTL, LTLMon.sat_next, annotateWord_length]
    exact exists_congr fun h ↦ ih hp ⟨i.val + 1, h⟩
  | untilOp φ ψ ih₁ ih₂ =>
    intro i
    simp only [expandAnnLTL, LTLMon.sat_untilOp]
    constructor
    · rintro ⟨j, hij, hjsat, hall⟩
      refine ⟨Fin.cast (annotateWord_length Ps w hw).symm j, hij, (ih₂ hp.2 j).mp hjsat,
        fun k hik hkj ↦ ?_⟩
      let k' : Fin w.length := Fin.cast (annotateWord_length Ps w hw) k
      have hk' : Fin.cast (annotateWord_length Ps w hw).symm k' = k := by ext; rfl
      rw [← hk']
      exact (ih₁ hp.1 k').mp (hall k' hik hkj)
    · rintro ⟨j, hij, hjsat, hall⟩
      let j' : Fin w.length := Fin.cast (annotateWord_length Ps w hw) j
      have hj' : Fin.cast (annotateWord_length Ps w hw).symm j' = j := by ext; rfl
      refine ⟨j', hij, (ih₂ hp.2 j').mpr (hj'.symm ▸ hjsat), fun k hik hkj ↦ ?_⟩
      exact (ih₁ hp.1 k).mpr (hall (Fin.cast (annotateWord_length Ps w hw).symm k) hik hkj)

/-- **Proposition 2 (forward direction, `FO(Mon) → LTL(Mon)`, `main.tex:382-383`)**: every `FO(Mon)`
sentence over a finite alphabet `α` defines the same language as some `LTL(Mon)` formula. -/
theorem foMon_to_ltlMon {α : Type*} [Finite α] (φ : (foMonLanguage α).Sentence) :
    ∃ ψ : LTLMon α, foMonLang φ = ψ.lang := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let Ps := collectPreds φ
  let φ' : (wordLanguage (α × (Fin Ps.length → Bool))).Sentence :=
    foMonToWordFO Ps φ fun _ h ↦ h
  obtain ⟨ψ', hψ'_pure, hψ'_lang⟩ := wordFO_to_pure_ltl φ'
  refine ⟨expandAnnLTL Ps ψ', ?_⟩
  ext w
  rw [mem_foMonLang_iff, mem_ltlMonLang_iff]
  refine exists_congr fun hw ↦ ?_
  have hw' : annotateWord Ps w hw ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    rw [annotateWord_length] at this
    exact hw (List.eq_nil_of_length_eq_zero this)
  have hreal := realize_foMonToWordFO Ps w hw φ (fun _ h ↦ h) Fin.elim0
  have hsub1 : (default : Empty → Fin w.length) = Empty.elim := Subsingleton.elim _ _
  have hsub2 : (default : Fin 0 → Fin w.length) = Fin.elim0 := Subsingleton.elim _ _
  have hsub3 : (default : Empty → Fin (annotateWord Ps w hw).length) = Empty.elim :=
    Subsingleton.elim _ _
  have hsub4 : (default : Fin 0 → Fin (annotateWord Ps w hw).length) =
      Fin.cast (annotateWord_length Ps w hw).symm ∘ Fin.elim0 := Subsingleton.elim _ _
  have hmemφ : @Sentence.Realize (foMonLanguage α) (Fin w.length) (foMonStructure w hw) φ ↔
      annotateWord Ps w hw ∈ WordFO.language φ' := by
    change @BoundedFormula.Realize _ _ (foMonStructure w hw) _ _ φ default default ↔
      @BoundedFormula.Realize _ _ (wordStructure (annotateWord Ps w hw)) _ _ φ' default default
    rw [hsub1, hsub2, hsub3, hsub4]
    exact hreal
  rw [hmemφ, hψ'_lang (annotateWord Ps w hw) hw', mem_ltlMonLang_iff]
  constructor
  · rintro ⟨_, hsat⟩
    exact (sat_expandAnnLTL Ps w hw ψ' hψ'_pure ⟨0, List.length_pos_of_ne_nil hw⟩).mpr hsat
  · intro hsat
    exact ⟨hw', (sat_expandAnnLTL Ps w hw ψ' hψ'_pure ⟨0, List.length_pos_of_ne_nil hw⟩).mp hsat⟩

/-- Recursive translation of an `LTL(Mon)` formula at position variable `x : Fin m` into an
`FO(Mon)` bounded formula with `m` bound variables. -/
private def ltlToFOMonAux {α : Type*} :
    {m : ℕ} → Fin m → LTLMon α → (foMonLanguage α).BoundedFormula Empty m
  | _, x, .letter a =>
      Relations.boundedFormula₁ (L := foMonLanguage α) (FOMonRel.letter a) (.var (.inr x))
  | _, x, .numPred Θ =>
      Relations.boundedFormula₁ (L := foMonLanguage α) (FOMonRel.numPred Θ) (.var (.inr x))
  | _, _, .bot => ⊥
  | _, x, .not φ => ∼ (ltlToFOMonAux x φ)
  | _, x, .or φ ψ => (ltlToFOMonAux x φ) ⊔ (ltlToFOMonAux x ψ)
  | m, x, .next φ =>
      let y : Fin (m + 1) := Fin.last m
      let x' : Fin (m + 1) := x.castSucc
      let z : Fin (m + 2) := Fin.last (m + 1)
      let xltY := Relations.boundedFormula₂ (L := foMonLanguage α) FOMonRel.lt
        (.var (.inr x')) (.var (.inr y))
      let noBetween := (∼ (Relations.boundedFormula₂ (L := foMonLanguage α) FOMonRel.lt
          (.var (.inr x'.castSucc)) (.var (.inr z)) ⊓
          Relations.boundedFormula₂ (L := foMonLanguage α) FOMonRel.lt
          (.var (.inr z)) (.var (.inr y.castSucc)))).all
      (xltY ⊓ noBetween ⊓ ltlToFOMonAux y φ).ex
  | m, x, .untilOp φ ψ =>
      let y : Fin (m + 1) := Fin.last m
      let x' : Fin (m + 1) := x.castSucc
      let z : Fin (m + 2) := Fin.last (m + 1)
      let xleY := (.equal (.var (.inr x')) (.var (.inr y))) ⊔
          Relations.boundedFormula₂ (L := foMonLanguage α) FOMonRel.lt
          (.var (.inr x')) (.var (.inr y))
      let xleZ := (.equal (.var (.inr x'.castSucc)) (.var (.inr z))) ⊔
          Relations.boundedFormula₂ (L := foMonLanguage α) FOMonRel.lt
          (.var (.inr x'.castSucc)) (.var (.inr z))
      let zltY := Relations.boundedFormula₂ (L := foMonLanguage α) FOMonRel.lt
          (.var (.inr z)) (.var (.inr y.castSucc))
      let allPhi := ((xleZ ⊓ zltY) ⟹ ltlToFOMonAux z φ).all
      (xleY ⊓ ltlToFOMonAux y ψ ⊓ allPhi).ex

private theorem realize_foMon_letter {α : Type*} {w : List α} {hw : w ≠ []} {m : ℕ}
    (a : α) (x : Fin m) (xs : Fin m → Fin w.length) :
    @BoundedFormula.Realize (foMonLanguage α) (Fin w.length) (foMonStructure w hw) Empty m
        (Relations.boundedFormula₁ (L := foMonLanguage α) (FOMonRel.letter a) (.var (.inr x)))
        Empty.elim xs ↔
      w[xs x] = a := by
  change @Structure.RelMap _ _ (foMonStructure w hw) 1 (FOMonRel.letter a) _ ↔ _
  rw [foMonStructure_relMap_letter]
  rfl

private theorem realize_foMon_numPred {α : Type*} {w : List α} {hw : w ≠ []} {m : ℕ}
    (Θ : UnaryNumPred) (x : Fin m) (xs : Fin m → Fin w.length) :
    @BoundedFormula.Realize (foMonLanguage α) (Fin w.length) (foMonStructure w hw) Empty m
        (Relations.boundedFormula₁ (L := foMonLanguage α) (FOMonRel.numPred Θ) (.var (.inr x)))
        Empty.elim xs ↔
      Θ.eval w.length (List.length_pos_of_ne_nil hw) (xs x).castSucc = true := by
  change @Structure.RelMap _ _ (foMonStructure w hw) 1 (FOMonRel.numPred Θ) _ ↔ _
  rw [foMonStructure_relMap_numPred]
  rfl

private theorem realize_foMon_lt {α : Type*} {w : List α} {hw : w ≠ []} {m : ℕ}
    (x y : Fin m) (xs : Fin m → Fin w.length) :
    @BoundedFormula.Realize (foMonLanguage α) (Fin w.length) (foMonStructure w hw) Empty m
        (Relations.boundedFormula₂ (L := foMonLanguage α) FOMonRel.lt
          (.var (.inr x)) (.var (.inr y)))
        Empty.elim xs ↔
      xs x < xs y := by
  change @Structure.RelMap _ _ (foMonStructure w hw) 2 FOMonRel.lt _ ↔ _
  rw [foMonStructure_relMap_lt]
  rfl

private theorem realize_foMon_equal {α : Type*} {w : List α} {hw : w ≠ []} {m : ℕ}
    (x y : Fin m) (xs : Fin m → Fin w.length) :
    @BoundedFormula.Realize (foMonLanguage α) (Fin w.length) (foMonStructure w hw) Empty m
        (.equal (.var (.inr x)) (.var (.inr y))) Empty.elim xs ↔
      xs x = xs y :=
  Iff.rfl

private theorem realize_ltlToFOMonAux {α : Type*} (w : List α) (hw : w ≠ []) :
    ∀ (φ : LTLMon α) {m : ℕ} (x : Fin m) (xs : Fin m → Fin w.length),
      @BoundedFormula.Realize (foMonLanguage α) (Fin w.length) (foMonStructure w hw) Empty m
          (ltlToFOMonAux x φ) Empty.elim xs ↔
        LTLMon.Sat w hw (xs x) φ := by
  intro φ
  induction φ with
  | letter a =>
    intro m x xs
    rw [LTLMon.sat_letter]
    exact realize_foMon_letter a x xs
  | numPred Θ =>
    intro m x xs
    rw [LTLMon.sat_numPred]
    exact realize_foMon_numPred Θ x xs
  | bot => intro m x xs; simp [ltlToFOMonAux]
  | not φ ih => intro m x xs; simp [ltlToFOMonAux, ih]
  | or φ ψ ih₁ ih₂ => intro m x xs; simp [ltlToFOMonAux, ih₁, ih₂]
  | next φ ih =>
    intro m x xs
    simp only [ltlToFOMonAux, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_not, realize_foMon_lt,
      Fin.snoc_castSucc, Fin.snoc_last, ih, LTLMon.sat_next]
    constructor
    · rintro ⟨y, ⟨hxy, hno⟩, hysat⟩
      have hsucc : y.val = (xs x).val + 1 := by
        have hlt : (xs x).val < y.val := hxy
        by_contra hne
        have hmid_lt : (xs x).val + 1 < w.length := by have := y.isLt; omega
        exact hno ⟨(xs x).val + 1, hmid_lt⟩
          ⟨Fin.lt_def.mpr (Nat.lt_succ_self _),
            Fin.lt_def.mpr (by change (xs x).val + 1 < y.val; omega)⟩
      refine ⟨by have := y.isLt; omega, ?_⟩
      have hy_eq : y = ⟨(xs x).val + 1, by have := y.isLt; omega⟩ := Fin.ext hsucc
      rwa [← hy_eq]
    · rintro ⟨h1, hsat⟩
      refine ⟨⟨(xs x).val + 1, h1⟩, ⟨Fin.lt_def.mpr (Nat.lt_succ_self _), fun z ⟨hxz, hzy⟩ ↦ ?_⟩,
        hsat⟩
      have h1' : (xs x).val < z.val := hxz
      have h2' : z.val < (xs x).val + 1 := hzy
      omega
  | untilOp φ ψ ih₁ ih₂ =>
    intro m x xs
    simp only [ltlToFOMonAux, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_sup, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      realize_foMon_equal, realize_foMon_lt, Fin.snoc_castSucc, Fin.snoc_last,
      ih₁, ih₂, LTLMon.sat_untilOp]
    constructor
    · rintro ⟨y, ⟨hle, hysat⟩, hall⟩
      refine ⟨y, ?_, hysat, fun k hxk hky ↦ hall k ⟨?_, hky⟩⟩
      · rcases hle with hEq | hlt
        · exact le_of_eq hEq
        · exact le_of_lt hlt
      · rcases eq_or_lt_of_le hxk with hEq | hlt
        · exact Or.inl hEq
        · exact Or.inr hlt
    · rintro ⟨y, hxy, hysat, hall⟩
      refine ⟨y, ⟨?_, hysat⟩, fun z ⟨hxz, hzy⟩ ↦ hall z ?_ hzy⟩
      · rcases eq_or_lt_of_le hxy with hEq | hlt
        · exact Or.inl hEq
        · exact Or.inr hlt
      · rcases hxz with hEq | hlt
        · exact le_of_eq hEq
        · exact le_of_lt hlt

/-- **Proposition 2 (backward direction, `LTL(Mon) → FO(Mon)`, `main.tex:346-348`)**: every
`LTL(Mon)` formula defines the same language as some `FO(Mon)` sentence. -/
theorem ltlMon_to_foMon {α : Type*} (ψ : LTLMon α) :
    ∃ φ : (foMonLanguage α).Sentence, foMonLang φ = ψ.lang := by
  let isFirst : (foMonLanguage α).BoundedFormula Empty 1 :=
    (∼ (Relations.boundedFormula₂ (L := foMonLanguage α) FOMonRel.lt
      (.var (.inr (Fin.last 1))) (.var (.inr (0 : Fin 1).castSucc)))).all
  let φ : (foMonLanguage α).Sentence := (isFirst ⊓ ltlToFOMonAux 0 ψ).ex
  refine ⟨φ, ?_⟩
  ext w
  rw [mem_foMonLang_iff, mem_ltlMonLang_iff]
  refine exists_congr fun hw ↦ ?_
  have hsub1 : (default : Empty → Fin w.length) = Empty.elim := Subsingleton.elim _ _
  have hsub2 : (default : Fin 0 → Fin w.length) = Fin.elim0 := Subsingleton.elim _ _
  change @BoundedFormula.Realize _ _ (foMonStructure w hw) _ _ φ default default ↔ _
  rw [hsub1, hsub2]
  simp only [φ, isFirst, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_not, realize_foMon_lt,
    Fin.snoc_castSucc, Fin.snoc_last, realize_ltlToFOMonAux w hw ψ 0]
  constructor
  · rintro ⟨x, hx0, hxsat⟩
    have hx : x = ⟨0, List.length_pos_of_ne_nil hw⟩ := by
      ext
      by_contra hne
      exact hx0 ⟨0, List.length_pos_of_ne_nil hw⟩ (Fin.lt_def.mpr (Nat.pos_of_ne_zero hne))
    rwa [← hx]
  · intro hsat
    refine ⟨⟨0, List.length_pos_of_ne_nil hw⟩, fun y hy ↦ ?_, hsat⟩
    exact Nat.not_lt_zero y.val hy

/-- **Proposition 2 (`\label{kamp}`, `main.tex:346-348`)**: Over any finite alphabet `α`, a
language `L` is definable in `FO(Mon)` iff it is definable in `LTL(Mon)`. -/
theorem foMon_iff_ltlMon {α : Type*} [Finite α] {L : _root_.Language α} :
    (∃ φ : (foMonLanguage α).Sentence, foMonLang φ = L) ↔
      (∃ ψ : LTLMon α, ψ.lang = L) := by
  constructor
  · rintro ⟨φ, rfl⟩
    obtain ⟨ψ, hψ⟩ := foMon_to_ltlMon φ
    exact ⟨ψ, hψ.symm⟩
  · rintro ⟨ψ, rfl⟩
    obtain ⟨φ, hφ⟩ := ltlMon_to_foMon ψ
    exact ⟨φ, hφ⟩

end Papers.arxiv_2310_03817
