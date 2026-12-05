module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Ziyi Guan, and Tiberiu Mosnoi,
   "Depth-3 Circuits for Inner Product", lipics-mfcs-2023-51, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2023.51. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2023_51.UpperBound

import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full upper bound for $\mathrm{IP}_n$ (Lemma 4 and combined $\Sigma_3^2$ upper bound)

This module completes Section 2 of `lipics-mfcs-2023-51`:

* `binEntropy_add_le`, `binEntropy_sub_le`: subadditivity and Lipschitz-type bound for binary
  entropy.
* `lemma4_cover` (**Lemma 4**): reduction from `ipHighSet n p` to `lemma4_warmup_cover` by
  guessing the set `S ⊆ {0, 1}²` of odd-multiplicity patterns and one representative coordinate
  per pattern in `S`, using at most
  `16 * n^4 * (1 + 2 * n * log 2) * (n + 1)^3 * (3 * exp 1 * n) * 2^((n/2) * xPatternEntropy2 p)`
  consistent canonical 2-CNFs.
* `sigmaThreeSize_ipFun_upper`: combining `lemma3_cover` and `lemma4_cover` at any threshold
  `p ∈ [1/4, 1/2]`.
-/

@[expose] public section

namespace Papers.lipics_mfcs_2023_51

open Cslib Cslib.Logic.PL Cslib.BitString
open Finset

/-! ### 1. Binary entropy subadditivity and variable lifting -/

/-- Subadditivity of `Real.binEntropy` on `[0, 1]` from concavity and `binEntropy 0 = 0`. -/
theorem binEntropy_add_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1) :
    Real.binEntropy (u + v) ≤ Real.binEntropy u + Real.binEntropy v := by
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h0 | hpos
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0]
  have hconc := Real.strictConcave_binEntropy.concaveOn
  have h1 := hconc.2 (show u + v ∈ Set.Icc (0 : ℝ) 1 from ⟨hpos.le, huv⟩)
    (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    (show 0 ≤ u / (u + v) by positivity) (show 0 ≤ v / (u + v) by positivity)
    (by field_simp [hpos.ne'])
  have h2 := hconc.2 (show u + v ∈ Set.Icc (0 : ℝ) 1 from ⟨hpos.le, huv⟩)
    (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    (show 0 ≤ v / (u + v) by positivity) (show 0 ≤ u / (u + v) by positivity)
    (by field_simp [hpos.ne']; ring)
  simp only [smul_eq_mul, mul_zero, Real.binEntropy_zero, add_zero] at h1 h2
  have hu_eq : u / (u + v) * (u + v) = u := by field_simp [hpos.ne']
  have hv_eq : v / (u + v) * (u + v) = v := by field_simp [hpos.ne']
  rw [hu_eq] at h1
  rw [hv_eq] at h2
  have hsum := add_le_add h1 h2
  have hlhs : u / (u + v) * Real.binEntropy (u + v) + v / (u + v) * Real.binEntropy (u + v) =
      Real.binEntropy (u + v) := by
    field_simp [hpos.ne']
  linarith

/-- Continuity bound `|binEntropy b - binEntropy a| ≤ binEntropy (b - a)` for `0 ≤ a ≤ b ≤ 1`. -/
theorem binEntropy_sub_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |Real.binEntropy b - Real.binEntropy a| ≤ Real.binEntropy (b - a) := by
  have h1 : Real.binEntropy b - Real.binEntropy a ≤ Real.binEntropy (b - a) := by
    have := binEntropy_add_le ha (sub_nonneg.2 hab) (by linarith)
    rw [add_sub_cancel] at this
    linarith
  have h2 : Real.binEntropy a - Real.binEntropy b ≤ Real.binEntropy (b - a) := by
    have := binEntropy_add_le (sub_nonneg.2 hb) (sub_nonneg.2 hab) (by linarith)
    rw [show (1 - b) + (b - a) = 1 - a by ring, Real.binEntropy_one_sub, Real.binEntropy_one_sub]
      at this
    linarith
  exact abs_sub_le_iff.2 ⟨h1, h2⟩

/-- Lifting a CNF along a variable map `f : V₁ → V₂` preserves width `≤ 2` and evaluates by
pullback. -/
def cnfMapVars {V₁ V₂ : Type*} (f : V₁ → V₂) (φ : CNF V₁) : CNF V₂ :=
  φ.map (List.map fun l => (f l.1, l.2))

theorem isTwoCNF_cnfMapVars {V₁ V₂ : Type*} (f : V₁ → V₂) {φ : CNF V₁} (hφ : IsTwoCNF φ) :
    IsTwoCNF (cnfMapVars f φ) := by
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
  rw [List.length_map]
  exact hφ c₀ hc₀

theorem eval_cnfMapVars {V₁ V₂ : Type*} (f : V₁ → V₂) (φ : CNF V₁) (σ : V₂ → Bool) :
    (cnfMapVars f φ).eval σ = φ.eval (σ ∘ f) := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  constructor
  · intro h c hc
    have hc' := h _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    rw [Clause.eval_eq_true_iff] at hc' ⊢
    obtain ⟨l, hl, hlσ⟩ := hc'
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl
    exact ⟨l₀, hl₀, hlσ⟩
  · intro h c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    rw [Clause.eval_eq_true_iff]
    obtain ⟨l₀, hl₀, hlσ⟩ := (Clause.eval_eq_true_iff _ _).1 (h c₀ hc₀)
    exact ⟨(f l₀.1, l₀.2), List.mem_map.2 ⟨l₀, hl₀, rfl⟩, hlσ⟩

/-! ### 2. Full Lemma 4 and combined `Σ₃^2` upper bound -/

private noncomputable def guessRemSet (n : ℕ)
    (g : Σ S : {S : Finset (Bool × Bool) // (true, true) ∈ S}, (S.1 → Fin n)) : Finset (Fin n) :=
  univ.filter fun i => i ∉ Finset.univ.image g.2

private noncomputable def guessLiftCNF {n : ℕ} (q : ℝ)
    (g : Σ S : {S : Finset (Bool × Bool) // (true, true) ∈ S}, (S.1 → Fin n))
    (hvalid : Function.Injective g.2 ∧ Even (guessRemSet n g).card)
    (φ : ConsistentTwoCNF (warmupAllowSet (2 * ((guessRemSet n g).card / 2)) q)) :
    ConsistentTwoCNF (ipAcceptSet n) :=
  let m := (guessRemSet n g).card / 2
  have hm2 : (guessRemSet n g).card = 2 * m := by obtain ⟨r, hr⟩ := hvalid.2; omega
  have hcard_eq : Fintype.card (↥(guessRemSet n g)) = 2 * m := by
    rw [Fintype.card_coe, hm2]
  let eRem : Fin (2 * m) ≃ ↥(guessRemSet n g) := (Fintype.equivFinOfCardEq hcard_eq).symm
  let liftVar : Fin (2 * m + 2 * m) → Fin (n + n) := fun v =>
    if hv : v.1 < 2 * m then Fin.castAdd n (eRem ⟨v.1, hv⟩).1
    else Fin.natAdd n (eRem ⟨v.1 - 2 * m, by omega⟩).1
  let unitClauses : CNF (Fin (n + n)) :=
    g.1.1.attach.toList.flatMap fun s =>
      [[(Fin.castAdd n (g.2 s), s.1.1)], [(Fin.natAdd n (g.2 s), s.1.2)]]
  have hunit_two : IsTwoCNF unitClauses := by
    intro c hc
    rw [List.mem_flatMap] at hc
    obtain ⟨s, -, hcs⟩ := hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcs
    rcases hcs with rfl | rfl <;> simp
  ⟨cnfToCanonTwoCNF (unitClauses ++ cnfMapVars liftVar φ.1.toCNF)
      (hunit_two.append (isTwoCNF_cnfMapVars liftVar φ.1.isTwoCNF_toCNF)),
    fun z hz => by
      have hunit_eval : unitClauses.eval z = true ↔
          ∀ s : g.1.1, fstBits z (g.2 s) = s.1.1 ∧ sndBits z (g.2 s) = s.1.2 := by
        rw [CNF.eval_eq_true_iff]
        constructor
        · intro h s
          have hx := h [(Fin.castAdd n (g.2 s), s.1.1)]
            (List.mem_flatMap.2 ⟨s, mem_toList.2 (mem_attach _ _), by simp⟩)
          have hy := h [(Fin.natAdd n (g.2 s), s.1.2)]
            (List.mem_flatMap.2 ⟨s, mem_toList.2 (mem_attach _ _), by simp⟩)
          obtain ⟨lx, hlx, hlxz⟩ := (Clause.eval_eq_true_iff _ _).1 hx
          obtain ⟨ly, hly, hlyz⟩ := (Clause.eval_eq_true_iff _ _).1 hy
          simp only [List.mem_singleton] at hlx hly
          subst hlx; subst hly
          exact ⟨hlxz, hlyz⟩
        · intro hall c hc
          rw [List.mem_flatMap] at hc
          obtain ⟨s, -, hcs⟩ := hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hcs
          rcases hcs with rfl | rfl
          · rw [Clause.eval_eq_true_iff]
            exact ⟨(Fin.castAdd n (g.2 s), s.1.1), by simp, (hall s).1⟩
          · rw [Clause.eval_eq_true_iff]
            exact ⟨(Fin.natAdd n (g.2 s), s.1.2), by simp, (hall s).2⟩
      rw [eval_cnfToCanonTwoCNF, CNF.eval_append, Bool.and_eq_true, hunit_eval,
        eval_cnfMapVars, CanonTwoCNF.eval_toCNF] at hz
      have hφz := φ.2 _ hz.2
      rw [warmupAllowSet_eq_filter, mem_filter] at hφz
      replace hφz := hφz.2
      rw [partialWarmupFun_eq_ite] at hφz
      have heven_rem : Even (patternCount (true, true)
          (fstBits (z ∘ liftVar)) (sndBits (z ∘ liftVar))) := by
        by_contra hnot
        rw [ite_eq_left (Nat.not_even_iff_odd.1 hnot)] at hφz
        exact hφz rfl
      let ones : Finset (Fin n) :=
        univ.filter fun i => fstBits z i = true ∧ sndBits z i = true
      let s11 : g.1.1 := ⟨(true, true), g.1.2⟩
      have hsplit : ones = insert (g.2 s11) (ones ∩ guessRemSet n g) := by
        ext i
        simp only [ones, guessRemSet, mem_insert, mem_inter, mem_filter, mem_univ, true_and,
          mem_image, not_exists]
        constructor
        · intro hi
          by_cases him : ∃ s : g.1.1, g.2 s = i
          · obtain ⟨s, rfl⟩ := him
            have hs := hz.1 s
            have hs_eq : s.1 = (true, true) :=
              Prod.ext (hs.1.symm.trans hi.1) (hs.2.symm.trans hi.2)
            left
            exact congrArg g.2 (Subtype.ext hs_eq)
          · right
            exact ⟨hi, fun s hs => him ⟨s, hs⟩⟩
        · rintro (rfl | ⟨hi, -⟩)
          · exact hz.1 s11
          · exact hi
      have hnotmem : g.2 s11 ∉ ones ∩ guessRemSet n g := by
        simp only [guessRemSet, mem_inter, mem_filter, mem_univ, true_and, mem_image, not_exists,
          not_and]
        intro _ h
        exact h s11 rfl
      have hlft_fst (j : Fin (2 * m)) :
          fstBits (z ∘ liftVar) j = fstBits z (eRem j).1 := by
        simp [fstBits, liftVar]
      have hlft_snd (j : Fin (2 * m)) :
          sndBits (z ∘ liftVar) j = sndBits z (eRem j).1 := by
        have hj : ¬ ((Fin.natAdd (2 * m) j : Fin (2 * m + 2 * m)).1 < 2 * m) := by
          simp [Fin.natAdd]
        have heq_sub :
            (⟨(Fin.natAdd (2 * m) j : Fin (2 * m + 2 * m)).1 - 2 * m, by omega⟩ :
              Fin (2 * m)) = j := by
          ext; simp [Fin.natAdd]
        simp only [sndBits_apply, Function.comp_apply, liftVar]
        rw [dite_eq_right hj, heq_sub]
      have hrem_bij : (ones ∩ guessRemSet n g).card =
          patternCount (true, true) (fstBits (z ∘ liftVar)) (sndBits (z ∘ liftVar)) := by
        refine Finset.card_bij (fun i hi => eRem.symm ⟨i, (mem_inter.1 hi).2⟩)
          (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ h => ?_) (fun j hj => ?_)
        · simp only [mem_filter, mem_univ, true_and, Prod.ext_iff, hlft_fst, hlft_snd,
            Equiv.apply_symm_apply]
          exact (mem_filter.1 (mem_inter.1 hi).1).2
        · exact congrArg Subtype.val (eRem.symm.injective h)
        · refine ⟨(eRem j).1, mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, (eRem j).2⟩,
            by simp⟩
          simp only [mem_filter, mem_univ, true_and, Prod.ext_iff, hlft_fst, hlft_snd] at hj
          exact hj
      have hones_odd : Odd ones.card := by
        rw [hsplit, card_insert_of_notMem hnotmem, hrem_bij]
        obtain ⟨r, hr⟩ := heven_rem
        exact ⟨r, by omega⟩
      simp only [ipAcceptSet_eq_filter, mem_filter, mem_univ, true_and, ipFun_eq_decide_odd]
      exact decide_eq_true hones_odd⟩

private theorem eval_guessLiftCNF {n : ℕ} (q : ℝ)
    (g : Σ S : {S : Finset (Bool × Bool) // (true, true) ∈ S}, (S.1 → Fin n))
    (hvalid : Function.Injective g.2 ∧ Even (guessRemSet n g).card)
    (φ : ConsistentTwoCNF (warmupAllowSet (2 * ((guessRemSet n g).card / 2)) q))
    (z : BitString (n + n)) :
    (guessLiftCNF q g hvalid φ).1.eval z = true ↔
      (∀ s : g.1.1, fstBits z (g.2 s) = s.1.1 ∧ sndBits z (g.2 s) = s.1.2) ∧
        φ.1.eval (fun v =>
          let m := (guessRemSet n g).card / 2
          have hm2 : (guessRemSet n g).card = 2 * m := by obtain ⟨r, hr⟩ := hvalid.2; omega
          have hcard_eq : Fintype.card (↥(guessRemSet n g)) = 2 * m := by
            rw [Fintype.card_coe, hm2]
          let eRem : Fin (2 * m) ≃ ↥(guessRemSet n g) := (Fintype.equivFinOfCardEq hcard_eq).symm
          z (if hv : v.1 < 2 * m then Fin.castAdd n (eRem ⟨v.1, hv⟩).1
            else Fin.natAdd n (eRem ⟨v.1 - 2 * m, by omega⟩).1)) = true := by
  dsimp only [guessLiftCNF]
  rw [eval_cnfToCanonTwoCNF, CNF.eval_append, Bool.and_eq_true, eval_cnfMapVars,
    CanonTwoCNF.eval_toCNF]
  refine and_congr ?_ Iff.rfl
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h s
    have hx := h [(Fin.castAdd n (g.2 s), s.1.1)]
      (List.mem_flatMap.2 ⟨s, mem_toList.2 (mem_attach _ _), by simp⟩)
    have hy := h [(Fin.natAdd n (g.2 s), s.1.2)]
      (List.mem_flatMap.2 ⟨s, mem_toList.2 (mem_attach _ _), by simp⟩)
    obtain ⟨lx, hlx, hlxz⟩ := (Clause.eval_eq_true_iff _ _).1 hx
    obtain ⟨ly, hly, hlyz⟩ := (Clause.eval_eq_true_iff _ _).1 hy
    simp only [List.mem_singleton] at hlx hly
    subst hlx; subst hly
    exact ⟨hlxz, hlyz⟩
  · intro hall c hc
    rw [List.mem_flatMap] at hc
    obtain ⟨s, -, hcs⟩ := hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcs
    rcases hcs with rfl | rfl
    · rw [Clause.eval_eq_true_iff]
      exact ⟨(Fin.castAdd n (g.2 s), s.1.1), by simp, (hall s).1⟩
    · rw [Clause.eval_eq_true_iff]
      exact ⟨(Fin.natAdd n (g.2 s), s.1.2), by simp, (hall s).2⟩

/-- **Lemma 4**: for `n ≥ 1` and `p ∈ [1/4, 1]`, `ipHighSet n p` is covered inside `ipAcceptSet n`
by at most
`16 * n^4 * (1 + 2 * n * log 2) * (n + 1)^3 * (3 * exp 1 * n) * 2^((n/2) * xPatternEntropy2 p)`
canonical 2-CNFs. -/
theorem lemma4_cover {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp14 : 1 / 4 ≤ p) (hp1 : p ≤ 1) :
    (intCoverOpt (ipHighSet n p) (ipAcceptSet n) : ℝ) ≤
      16 * (n : ℝ) ^ 4 * (1 + (n + n : ℕ) * Real.log 2) * ((n + 1 : ℝ) ^ 3) *
        (3 * Real.exp 1 * n) * (2 : ℝ) ^ (((n : ℝ) / 2) * xPatternEntropy2 p) := by
  classical
  let q : ℝ := max 0 (p - 1 / n)
  have hq0 : 0 ≤ q := le_max_left _ _
  have hq1 : q ≤ 1 := max_le (by norm_num) (by linarith [show (0 : ℝ) < 1 / n by positivity])
  let p_star : ℝ := max (1 / 4) q
  have hpstar_eq : p_star = max (1 / 4) (p - 1 / n) := by
    simp only [p_star, q]
    rw [← max_assoc, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  let GuessT := Σ S : {S : Finset (Bool × Bool) // (true, true) ∈ S}, (S.1 → Fin n)
  let remSet : GuessT → Finset (Fin n) := guessRemSet n
  let coverOfGuess (g : GuessT) : Finset (ConsistentTwoCNF (ipAcceptSet n)) :=
    if hvalid : Function.Injective g.2 ∧ Even (remSet g).card then
      let m := (remSet g).card / 2
      let G_m := Classical.choose (exists_isIntCover_card_eq (warmupOneSet_subset (2 * m) q))
      G_m.image (guessLiftCNF q g hvalid)
    else ∅
  let G : Finset (ConsistentTwoCNF (ipAcceptSet n)) := univ.biUnion coverOfGuess
  have hG : IsIntCover (ipHighSet n p) (ipAcceptSet n) G := by
    intro z hz
    simp only [ipHighSet_eq_filter, mem_filter, mem_univ, true_and] at hz
    let x := fstBits z
    let y := sndBits z
    let S : Finset (Bool × Bool) := univ.filter fun s => Odd (patternCount s x y)
    have hS11 : (true, true) ∈ S := by
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have h1 := hz.1
      rw [ipFun_eq_decide_odd] at h1
      simpa [patternCount_eq_card, x, y, Prod.ext_iff] using of_decide_eq_true h1
    have hchoose (s : S) : ∃ i : Fin n, (x i, y i) = s.1 := by
      have hodd : Odd (patternCount s.1 x y) := (mem_filter.1 s.2).2
      have hpos : 0 < #{i : Fin n | (x i, y i) = s.1} := Nat.pos_of_ne_zero fun h0 => by
        rw [patternCount_eq_card, h0] at hodd
        exact Nat.not_odd_zero hodd
      obtain ⟨i, hi⟩ := card_pos.1 hpos
      exact ⟨i, (mem_filter.1 hi).2⟩
    let inj : S → Fin n := fun s => Classical.choose (hchoose s)
    have hinj_spec (s : S) : (x (inj s), y (inj s)) = s.1 := Classical.choose_spec (hchoose s)
    have hinj_inj : Function.Injective inj := by
      intro s₁ s₂ h
      apply Subtype.ext
      rw [← hinj_spec s₁, ← hinj_spec s₂, h]
    let g : GuessT := ⟨⟨S, hS11⟩, inj⟩
    have hev_rem : Even (remSet g).card := by
      have hpart : (remSet g).card =
          ∑ s : Bool × Bool, #{i ∈ remSet g | (x i, y i) = s} :=
        Finset.card_eq_sum_card_fiberwise (f := fun i => (x i, y i)) fun i _ => mem_univ _
      rw [hpart]
      refine Finset.sum_induction _ Even (fun _ _ ha hb => ha.add hb) (Even.zero) fun s _ => ?_
      by_cases hs : s ∈ S
      · have hs_count : #{i : Fin n | (x i, y i) = s} =
            #{i ∈ remSet g | (x i, y i) = s} + 1 := by
          have heq : univ.filter (fun i : Fin n => (x i, y i) = s) =
              insert (inj ⟨s, hs⟩) ((remSet g).filter (fun i : Fin n => (x i, y i) = s)) := by
            ext i
            simp only [remSet, guessRemSet, mem_insert, mem_filter, mem_univ, true_and, mem_image,
              not_exists]
            constructor
            · intro hi
              by_cases him : ∃ t : S, inj t = i
              · obtain ⟨t, rfl⟩ := him
                left
                exact congrArg inj (Subtype.ext ((hinj_spec t).symm.trans hi))
              · right
                exact ⟨fun t ht => him ⟨t, ht⟩, hi⟩
            · rintro (rfl | ⟨-, hi⟩)
              · exact hinj_spec ⟨s, hs⟩
              · exact hi
          have hnot : inj ⟨s, hs⟩ ∉ (remSet g).filter (fun i : Fin n => (x i, y i) = s) := by
            simp only [remSet, guessRemSet, mem_filter, mem_univ, true_and, mem_image, not_exists]
            intro h
            exact h.1 ⟨s, hs⟩ rfl
          rw [heq, card_insert_of_notMem hnot]
        have hodd : Odd #{i : Fin n | (x i, y i) = s} := (mem_filter.1 hs).2
        rw [hs_count] at hodd
        exact Nat.not_odd_iff_even.1 (Nat.odd_add_one.1 hodd)
      · have heq : univ.filter (fun i : Fin n => (x i, y i) = s) =
            (remSet g).filter (fun i : Fin n => (x i, y i) = s) := by
          ext i
          simp only [remSet, guessRemSet, mem_filter, mem_univ, true_and, mem_image, not_exists]
          refine ⟨fun hi => ⟨fun t ht => hs ?_, hi⟩, fun h => h.2⟩
          rw [← hi, ← ht, hinj_spec t]
          exact t.2
        have hev : Even #{i : Fin n | (x i, y i) = s} := by
          rw [← Nat.not_odd_iff_even]
          intro ho
          exact hs (mem_filter.2 ⟨mem_univ _, ho⟩)
        rw [heq] at hev
        exact hev
    have hvalid : Function.Injective g.2 ∧ Even (remSet g).card := ⟨hinj_inj, hev_rem⟩
    let m := (remSet g).card / 2
    have hm2 : (remSet g).card = 2 * m := by obtain ⟨r, hr⟩ := hvalid.2; omega
    have hcard_eq : Fintype.card (↥(remSet g)) = 2 * m := by rw [Fintype.card_coe, hm2]
    let eRem : Fin (2 * m) ≃ ↥(remSet g) := (Fintype.equivFinOfCardEq hcard_eq).symm
    let liftVar : Fin (2 * m + 2 * m) → Fin (n + n) := fun v =>
      if hv : v.1 < 2 * m then Fin.castAdd n (eRem ⟨v.1, hv⟩).1
      else Fin.natAdd n (eRem ⟨v.1 - 2 * m, by omega⟩).1
    let z' : BitString (2 * m + 2 * m) := z ∘ liftVar
    have hlft_fst (j : Fin (2 * m)) : fstBits z' j = x (eRem j).1 := by
      simp [z', fstBits, liftVar, x]
    have hlft_snd (j : Fin (2 * m)) : sndBits z' j = y (eRem j).1 := by
      have hj : ¬ ((Fin.natAdd (2 * m) j : Fin (2 * m + 2 * m)).1 < 2 * m) := by
        simp [Fin.natAdd]
      have heq_sub :
          (⟨(Fin.natAdd (2 * m) j : Fin (2 * m + 2 * m)).1 - 2 * m, by omega⟩ : Fin (2 * m)) =
            j := by
        ext; simp [Fin.natAdd]
      simp only [z', sndBits_apply, Function.comp_apply, liftVar, y]
      rw [dite_eq_right hj, heq_sub]
    have hev_z' : ∀ s : Bool × Bool, Even (patternCount s (fstBits z') (sndBits z')) := by
      intro s
      have hcard_pat : patternCount s (fstBits z') (sndBits z') =
          #{i ∈ remSet g | (x i, y i) = s} := by
        refine Finset.card_bij (fun j _ => (eRem j).1) (fun j hj => ?_)
          (fun j₁ _ j₂ _ h => eRem.injective (Subtype.ext h)) (fun i hi => ?_)
        · simp only [mem_filter, mem_univ, true_and, hlft_fst, hlft_snd] at hj
          exact mem_filter.2 ⟨(eRem j).2, hj⟩
        · refine ⟨eRem.symm ⟨i, (mem_filter.1 hi).1⟩, ?_, by simp⟩
          simp only [mem_filter, mem_univ, true_and, hlft_fst, hlft_snd, Equiv.apply_symm_apply]
          exact (mem_filter.1 hi).2
      rw [hcard_pat]
      by_cases hs : s ∈ S
      · have hs_count : #{i : Fin n | (x i, y i) = s} =
            #{i ∈ remSet g | (x i, y i) = s} + 1 := by
          have heq : univ.filter (fun i : Fin n => (x i, y i) = s) =
              insert (inj ⟨s, hs⟩) ((remSet g).filter (fun i : Fin n => (x i, y i) = s)) := by
            ext i
            simp only [remSet, guessRemSet, mem_insert, mem_filter, mem_univ, true_and, mem_image,
              not_exists]
            constructor
            · intro hi
              by_cases him : ∃ t : S, inj t = i
              · obtain ⟨t, rfl⟩ := him; left
                exact congrArg inj (Subtype.ext ((hinj_spec t).symm.trans hi))
              · right; exact ⟨fun t ht => him ⟨t, ht⟩, hi⟩
            · rintro (rfl | ⟨-, hi⟩)
              · exact hinj_spec ⟨s, hs⟩
              · exact hi
          have hnot : inj ⟨s, hs⟩ ∉ (remSet g).filter (fun i : Fin n => (x i, y i) = s) := by
            simp only [remSet, guessRemSet, mem_filter, mem_univ, true_and, mem_image, not_exists]
            intro h; exact h.1 ⟨s, hs⟩ rfl
          rw [heq, card_insert_of_notMem hnot]
        have hodd : Odd #{i : Fin n | (x i, y i) = s} := (mem_filter.1 hs).2
        rw [hs_count] at hodd; exact Nat.not_odd_iff_even.1 (Nat.odd_add_one.1 hodd)
      · have heq : univ.filter (fun i : Fin n => (x i, y i) = s) =
            (remSet g).filter (fun i : Fin n => (x i, y i) = s) := by
          ext i
          simp only [remSet, guessRemSet, mem_filter, mem_univ, true_and, mem_image, not_exists]
          refine ⟨fun hi => ⟨fun t ht => hs (by rw [← hi, ← ht, hinj_spec t]; exact t.2), hi⟩,
            fun h => h.2⟩
        have hev : Even #{i : Fin n | (x i, y i) = s} := by
          rw [← Nat.not_odd_iff_even]
          exact fun ho => hs (mem_filter.2 ⟨mem_univ _, ho⟩)
        rwa [heq] at hev
    have hq_z' : q ≤ patternFrac (true, true) (fstBits z') (sndBits z') := by
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · have h11_1 : patternCount (true, true) x y = 1 := by
          have hrem0 : remSet g = ∅ := card_eq_zero.1 (by omega)
          have heq : univ.filter (fun i : Fin n => (x i, y i) = (true, true)) =
              {inj ⟨(true, true), hS11⟩} := by
            ext i
            simp only [mem_filter, mem_univ, true_and, mem_singleton]
            constructor
            · intro hi
              by_contra hne
              have him : i ∉ Finset.univ.image inj := by
                simp only [mem_image, mem_univ, true_and, not_exists]
                intro t ht
                apply hne
                rw [← ht]
                exact congrArg inj (Subtype.ext ((hinj_spec t).symm.trans (ht.symm ▸ hi)))
              have hmem : i ∈ remSet g := mem_filter.2 ⟨mem_univ _, him⟩
              rw [hrem0] at hmem
              simp at hmem
            · rintro rfl; exact hinj_spec ⟨(true, true), hS11⟩
          rw [patternCount_eq_card, heq, card_singleton]
        have hpn : p * n ≤ 1 := by
          have h1 : p ≤ (patternCount (true, true) x y : ℝ) / n := hz.2
          rw [le_div_iff₀ (by exact_mod_cast hn)] at h1
          rwa [h11_1, Nat.cast_one] at h1
        have hq0_eq : q = 0 := by
          have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
          have hple : p ≤ 1 / n := (le_div_iff₀ hnpos).2 hpn
          exact max_eq_left (by linarith)
        rw [hq0_eq, patternFrac_eq_div]
        positivity
      · refine max_le (by rw [patternFrac_eq_div]; positivity) ?_
        have hcnt_sub : patternCount (true, true) (fstBits z') (sndBits z') + 1 =
            patternCount (true, true) x y := by
          have heq : univ.filter (fun i : Fin n => (x i, y i) = (true, true)) =
              insert (inj ⟨(true, true), hS11⟩)
                ((remSet g).filter (fun i : Fin n => (x i, y i) = (true, true))) := by
            ext i
            simp only [remSet, guessRemSet, mem_insert, mem_filter, mem_univ, true_and, mem_image,
              not_exists]
            constructor
            · intro hi
              by_cases him : ∃ t : S, inj t = i
              · obtain ⟨t, rfl⟩ := him; left
                exact congrArg inj (Subtype.ext ((hinj_spec t).symm.trans hi))
              · right; exact ⟨fun t ht => him ⟨t, ht⟩, hi⟩
            · rintro (rfl | ⟨-, hi⟩)
              · exact hinj_spec ⟨(true, true), hS11⟩
              · exact hi
          have hnot : inj ⟨(true, true), hS11⟩ ∉
              (remSet g).filter (fun i : Fin n => (x i, y i) = (true, true)) := by
            simp only [remSet, guessRemSet, mem_filter, mem_univ, true_and, mem_image, not_exists]
            intro h; exact h.1 ⟨(true, true), hS11⟩ rfl
          have hcard_pat : patternCount (true, true) (fstBits z') (sndBits z') =
              #{i ∈ remSet g | (x i, y i) = (true, true)} := by
            refine Finset.card_bij (fun j _ => (eRem j).1) (fun j hj => ?_)
              (fun j₁ _ j₂ _ h => eRem.injective (Subtype.ext h)) (fun i hi => ?_)
            · simp only [mem_filter, mem_univ, true_and, hlft_fst, hlft_snd] at hj
              exact mem_filter.2 ⟨(eRem j).2, hj⟩
            · refine ⟨eRem.symm ⟨i, (mem_filter.1 hi).1⟩, ?_, by simp⟩
              simp only [mem_filter, mem_univ, true_and, hlft_fst, hlft_snd, Equiv.apply_symm_apply]
              exact (mem_filter.1 hi).2
          have hpat_eq : patternCount (true, true) x y =
              (univ.filter (fun i : Fin n => (x i, y i) = (true, true))).card := rfl
          rw [hcard_pat, hpat_eq, heq, card_insert_of_notMem hnot, add_comm]
        have hm2_le_n : (2 * m : ℝ) ≤ n := by
          have : (remSet g).card ≤ n := by simpa using card_le_univ (remSet g)
          exact_mod_cast hm2 ▸ this
        have hpn : p * n ≤ (patternCount (true, true) x y : ℝ) := by
          have h1 := hz.2
          rwa [patternFrac_eq_div, le_div_iff₀ (by exact_mod_cast hn)] at h1
        have hnum_ge : p * n - 1 ≤ (patternCount (true, true) (fstBits z') (sndBits z') : ℝ) := by
          have hcast : (patternCount (true, true) (fstBits z') (sndBits z') : ℝ) + 1 =
              patternCount (true, true) x y := by exact_mod_cast hcnt_sub
          linarith
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        have hm2_pos : (0 : ℝ) < 2 * m := by exact_mod_cast (by omega : 0 < 2 * m)
        calc p - 1 / n = (p * n - 1) / n := by field_simp [hn_pos.ne']
          _ ≤ (patternCount (true, true) (fstBits z') (sndBits z') : ℝ) / n :=
              div_le_div_of_nonneg_right hnum_ge hn_pos.le
          _ ≤ (patternCount (true, true) (fstBits z') (sndBits z') : ℝ) / (2 * m) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) hm2_pos hm2_le_n
          _ = patternFrac (true, true) (fstBits z') (sndBits z') := by
              rw [patternFrac_eq_div]; push_cast; rfl
    have hz'_one : z' ∈ warmupOneSet (2 * m) q := by
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have hnotodd : ¬ Odd (patternCount (true, true) (fstBits z') (sndBits z')) :=
        Nat.not_odd_iff_even.2 (hev_z' (true, true))
      simp [partialWarmupFun_eq_ite, hnotodd, hev_z', hq_z']
    have hGm_cov :=
      (Classical.choose_spec (exists_isIntCover_card_eq (warmupOneSet_subset (2 * m) q))).1
    obtain ⟨φ, hφG, hφz'⟩ := hGm_cov z' hz'_one
    refine ⟨guessLiftCNF q g hvalid φ, mem_biUnion.2 ⟨g, mem_univ _, ?_⟩, ?_⟩
    · simp only [coverOfGuess, dite_eq_left hvalid]
      exact mem_image_of_mem _ hφG
    · rw [eval_guessLiftCNF]
      refine ⟨fun s => ⟨?_, ?_⟩, ?_⟩
      · simpa [x] using congrArg Prod.fst (hinj_spec s)
      · simpa [y] using congrArg Prod.snd (hinj_spec s)
      · exact hφz'
  have hcover_bound (g : GuessT) :
      ((coverOfGuess g).card : ℝ) ≤
        (1 + (n + n : ℕ) * Real.log 2) * ((n + 1 : ℝ) ^ 3) *
          (3 * Real.exp 1 * n) * (2 : ℝ) ^ (((n : ℝ) / 2) * xPatternEntropy2 p) := by
    by_cases hvalid : Function.Injective g.2 ∧ Even (remSet g).card
    · simp only [coverOfGuess, dite_eq_left hvalid]
      set m := (remSet g).card / 2
      have hm_le : (m : ℝ) ≤ (n : ℝ) / 2 := by
        have : (remSet g).card ≤ n := by simpa using card_le_univ (remSet g)
        have h2m : 2 * m ≤ n := by obtain ⟨r, hr⟩ := hvalid.2; omega
        have : (2 * m : ℝ) ≤ n := by exact_mod_cast h2m
        linarith
      have hw := lemma4_warmup_cover m hq1
      change (intCoverOpt (warmupOneSet (2 * m) q) (warmupAllowSet (2 * m) q) : ℝ) ≤
        (1 + (2 * m + 2 * m : ℕ) * Real.log 2) * ((m + 1 : ℝ) ^ 3) *
          (2 : ℝ) ^ ((m : ℝ) * xPatternEntropy2 p_star) at hw
      have hGm_card :
          (Classical.choose (exists_isIntCover_card_eq (warmupOneSet_subset (2 * m) q))).card =
            intCoverOpt (warmupOneSet (2 * m) q) (warmupAllowSet (2 * m) q) :=
        (Classical.choose_spec (exists_isIntCover_card_eq (warmupOneSet_subset (2 * m) q))).2
      have h1 :
          ((Classical.choose (exists_isIntCover_card_eq
              (warmupOneSet_subset (2 * m) q))).image (guessLiftCNF q g hvalid)).card ≤
            intCoverOpt (warmupOneSet (2 * m) q) (warmupAllowSet (2 * m) q) :=
        Finset.card_image_le.trans_eq hGm_card
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hp0_star : 0 ≤ p_star := le_trans (by norm_num) (hpstar_eq ▸ le_max_left _ _)
      have hp_ge : p_star ≤ p := by
        rw [hpstar_eq]
        exact max_le hp14 (by linarith [show (0 : ℝ) ≤ 1 / n by positivity])
      have hxp_nn : 0 ≤ xPatternEntropy2 p_star := by
        rw [xPatternEntropy2_eq_div]
        exact div_nonneg (Real.qaryEntropy_nonneg (by linarith) (by linarith)) hlog2_pos.le
      have h2m_le : (2 : ℝ) ^ ((m : ℝ) * xPatternEntropy2 p_star) ≤
          (2 : ℝ) ^ (((n : ℝ) / 2) * xPatternEntropy2 p_star) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hm_le hxp_nn)
      have hcoeff1 : (1 + (2 * m + 2 * m : ℕ) * Real.log 2) ≤ 1 + (n + n : ℕ) * Real.log 2 := by
        have h4m : (2 * m + 2 * m : ℕ) ≤ n + n := by
          have : (remSet g).card ≤ n := by simpa using card_le_univ (remSet g)
          omega
        gcongr
      have hcoeff2 : ((m + 1 : ℝ) ^ 3) ≤ ((n + 1 : ℝ) ^ 3) := by
        have : (m : ℝ) ≤ n := by linarith [hm_le, (show (0 : ℝ) ≤ n by positivity)]
        gcongr
      have hdiff_le : p - p_star ≤ 1 / n := by
        have hge : p - 1 / n ≤ p_star := hpstar_eq ▸ le_max_right _ _
        linarith
      have hbin_half :
          ((n : ℝ) / 2) * (Real.binEntropy p_star - Real.binEntropy p) ≤ 1 + Real.log n := by
        rcases eq_or_lt_of_le hn with rfl | hn2
        · have hle_log2 : Real.binEntropy p_star ≤ Real.log 2 := Real.binEntropy_le_log_two
          have hlog2_le1 : Real.log 2 ≤ 1 := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hp_nn : 0 ≤ Real.binEntropy p := Real.binEntropy_nonneg (by linarith) hp1
          simp only [Nat.cast_one, Real.log_one, add_zero]
          linarith
        · have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
          have h1n_pos : (0 : ℝ) < 1 / n := by positivity
          have h1n_le12 : (1 : ℝ) / n ≤ 2⁻¹ := by
            have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hn2'
            simpa [one_div] using this
          have h1n_lt1 : (1 : ℝ) / n < 1 := by linarith
          have hsub : Real.binEntropy p_star - Real.binEntropy p ≤
              Real.binEntropy (p - p_star) := by
            linarith [(abs_le.1 (binEntropy_sub_le hp0_star hp_ge hp1)).1]
          have hmono := Real.binEntropy_strictMonoOn.monotoneOn
            (show p - p_star ∈ Set.Icc (0 : ℝ) 2⁻¹ from ⟨sub_nonneg.2 hp_ge, by linarith⟩)
            (show (1 : ℝ) / n ∈ Set.Icc (0 : ℝ) 2⁻¹ from ⟨h1n_pos.le, h1n_le12⟩) hdiff_le
          have hbound := Cslib.binEntropy_le_mul_log_exp_one_div h1n_pos h1n_lt1
          have hlog_eq : Real.log (Real.exp 1 / (1 / (n : ℝ))) = 1 + Real.log n := by
            rw [one_div, div_inv_eq_mul, Real.log_mul (Real.exp_pos 1).ne' (by positivity),
              Real.log_exp]
          rw [hlog_eq] at hbound
          have hdiv : ((n : ℝ) / 2) * ((1 / (n : ℝ)) * (1 + Real.log n)) =
              (1 / 2) * (1 + Real.log n) := by
            have hn_ne : (n : ℝ) ≠ 0 := by positivity
            field_simp [hn_ne]
          have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
          have hmul_le : ((n : ℝ) / 2) * (Real.binEntropy p_star - Real.binEntropy p) ≤
              (1 / 2) * (1 + Real.log n) := by
            calc ((n : ℝ) / 2) * (Real.binEntropy p_star - Real.binEntropy p)
                ≤ ((n : ℝ) / 2) * ((1 / (n : ℝ)) * (1 + Real.log n)) :=
                  mul_le_mul_of_nonneg_left (hsub.trans (hmono.trans hbound)) (by positivity)
              _ = (1 / 2) * (1 + Real.log n) := hdiv
          linarith
      have hqary_diff :
          ((n : ℝ) / 2) * (Real.qaryEntropy 4 (1 - p_star) - Real.qaryEntropy 4 (1 - p)) ≤
            Real.log 3 + 1 + Real.log n := by
        have hq1 : Real.qaryEntropy 4 (1 - p_star) =
            (1 - p_star) * Real.log 3 + Real.binEntropy p_star := by
          rw [Real.qaryEntropy, show ((4 : ℕ) : ℤ) - 1 = (3 : ℤ) by norm_num, Int.cast_ofNat,
            Real.binEntropy_one_sub]
        have hq2 : Real.qaryEntropy 4 (1 - p) = (1 - p) * Real.log 3 + Real.binEntropy p := by
          rw [Real.qaryEntropy, show ((4 : ℕ) : ℤ) - 1 = (3 : ℤ) by norm_num, Int.cast_ofNat,
            Real.binEntropy_one_sub]
        have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
        have hterm1 : ((n : ℝ) / 2) * ((p - p_star) * Real.log 3) ≤ Real.log 3 := by
          have hn_ne : (n : ℝ) ≠ 0 := by positivity
          calc ((n : ℝ) / 2) * ((p - p_star) * Real.log 3)
              ≤ ((n : ℝ) / 2) * ((1 / (n : ℝ)) * Real.log 3) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hdiff_le hlog3_nn) (by positivity)
            _ = (1 / 2) * Real.log 3 := by field_simp [hn_ne]
            _ ≤ Real.log 3 := by linarith
        rw [hq1, hq2]
        have hsplit : ((n : ℝ) / 2) *
            (((1 - p_star) * Real.log 3 + Real.binEntropy p_star) -
              ((1 - p) * Real.log 3 + Real.binEntropy p)) =
            ((n : ℝ) / 2) * ((p - p_star) * Real.log 3) +
              ((n : ℝ) / 2) * (Real.binEntropy p_star - Real.binEntropy p) := by ring
        rw [hsplit]
        linarith
      have hpow_shift :
          (2 : ℝ) ^ (((n : ℝ) / 2) * xPatternEntropy2 p_star) ≤
            (3 * Real.exp 1 * n) * (2 : ℝ) ^ (((n : ℝ) / 2) * xPatternEntropy2 p) := by
        have hexp_eq :
            (2 : ℝ) ^ (((n : ℝ) / 2) * (xPatternEntropy2 p_star - xPatternEntropy2 p)) =
              Real.exp (((n : ℝ) / 2) *
                (Real.qaryEntropy 4 (1 - p_star) - Real.qaryEntropy 4 (1 - p))) := by
          rw [xPatternEntropy2_eq_div, xPatternEntropy2_eq_div,
            Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
          congr 1
          field_simp [hlog2_pos.ne']
        have hrhs_exp : (3 : ℝ) * Real.exp 1 * n = Real.exp (Real.log 3 + 1 + Real.log n) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by positivity)]
        have hratio :
            (2 : ℝ) ^ (((n : ℝ) / 2) * (xPatternEntropy2 p_star - xPatternEntropy2 p)) ≤
              3 * Real.exp 1 * n := by
          rw [hexp_eq, hrhs_exp]
          exact Real.exp_le_exp.2 hqary_diff
        have hmul := mul_le_mul_of_nonneg_right hratio
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (((n : ℝ) / 2) * xPatternEntropy2 p))
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hmul
        simpa [show ((n : ℝ) / 2) * (xPatternEntropy2 p_star - xPatternEntropy2 p) +
          ((n : ℝ) / 2) * xPatternEntropy2 p = ((n : ℝ) / 2) * xPatternEntropy2 p_star by ring]
          using hmul
      calc (((Classical.choose (exists_isIntCover_card_eq
              (warmupOneSet_subset (2 * m) q))).image (guessLiftCNF q g hvalid)).card : ℝ)
          ≤ (intCoverOpt (warmupOneSet (2 * m) q) (warmupAllowSet (2 * m) q) : ℝ) := by
            exact_mod_cast h1
        _ ≤ (1 + (2 * m + 2 * m : ℕ) * Real.log 2) * ((m + 1 : ℝ) ^ 3) *
              (2 : ℝ) ^ ((m : ℝ) * xPatternEntropy2 p_star) := hw
        _ ≤ (1 + (n + n : ℕ) * Real.log 2) * ((n + 1 : ℝ) ^ 3) *
              (2 : ℝ) ^ (((n : ℝ) / 2) * xPatternEntropy2 p_star) := by
            gcongr
        _ ≤ (1 + (n + n : ℕ) * Real.log 2) * ((n + 1 : ℝ) ^ 3) *
              ((3 * Real.exp 1 * n) * (2 : ℝ) ^ (((n : ℝ) / 2) * xPatternEntropy2 p)) := by
            gcongr
        _ = (1 + (n + n : ℕ) * Real.log 2) * ((n + 1 : ℝ) ^ 3) *
              (3 * Real.exp 1 * n) * (2 : ℝ) ^ (((n : ℝ) / 2) * xPatternEntropy2 p) := by ring
    · simp only [coverOfGuess, dite_eq_right hvalid, card_empty, Nat.cast_zero]
      positivity
  have hguess_card : (Fintype.card GuessT : ℝ) ≤ 16 * (n : ℝ) ^ 4 := by
    have hcard_nat : Fintype.card GuessT ≤ 16 * n ^ 4 := by
      rw [Fintype.card_sigma]
      have hterm : ∀ S : {S : Finset (Bool × Bool) // (true, true) ∈ S},
          Fintype.card (S.1 → Fin n) ≤ n ^ 4 := by
        intro S
        rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
        exact Nat.pow_le_pow_right hn (by simpa using Finset.card_le_univ S.1)
      have hsub_card :
          Fintype.card {S : Finset (Bool × Bool) // (true, true) ∈ S} ≤ 16 := by
        have h1 := Fintype.card_subtype_le (fun S : Finset (Bool × Bool) => (true, true) ∈ S)
        have h2 : Fintype.card (Finset (Bool × Bool)) = 16 := by
          rw [Fintype.card_finset, Fintype.card_prod, Fintype.card_bool]
          norm_num
        omega
      calc ∑ S : {S : Finset (Bool × Bool) // (true, true) ∈ S}, Fintype.card (S.1 → Fin n)
          ≤ ∑ _S : {S : Finset (Bool × Bool) // (true, true) ∈ S}, n ^ 4 :=
            Finset.sum_le_sum fun S _ => hterm S
        _ = Fintype.card {S : Finset (Bool × Bool) // (true, true) ∈ S} * n ^ 4 := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ 16 * n ^ 4 := Nat.mul_le_mul_right _ hsub_card
    exact_mod_cast hcard_nat
  have hG_le : (G.card : ℝ) ≤ ∑ _g : GuessT,
      ((1 + (n + n : ℕ) * Real.log 2) * ((n + 1 : ℝ) ^ 3) *
        (3 * Real.exp 1 * n) * (2 : ℝ) ^ (((n : ℝ) / 2) * xPatternEntropy2 p)) := by
    have h1 : (G.card : ℝ) ≤ ∑ g : GuessT, ((coverOfGuess g).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    exact h1.trans (Finset.sum_le_sum fun g _ => hcover_bound g)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hG_le
  have hint_le : (intCoverOpt (ipHighSet n p) (ipAcceptSet n) : ℝ) ≤ G.card := by
    exact_mod_cast intCoverOpt_le_card hG
  have hrhs_nn : 0 ≤ (1 + (n + n : ℕ) * Real.log 2) * ((n + 1 : ℝ) ^ 3) *
      (3 * Real.exp 1 * n) * (2 : ℝ) ^ (((n : ℝ) / 2) * xPatternEntropy2 p) := by
    positivity
  calc (intCoverOpt (ipHighSet n p) (ipAcceptSet n) : ℝ)
      ≤ G.card := hint_le
    _ ≤ (Fintype.card GuessT : ℝ) *
          ((1 + (n + n : ℕ) * Real.log 2) * ((n + 1 : ℝ) ^ 3) *
            (3 * Real.exp 1 * n) * (2 : ℝ) ^ (((n : ℝ) / 2) * xPatternEntropy2 p)) := hG_le
    _ ≤ (16 * (n : ℝ) ^ 4) *
          ((1 + (n + n : ℕ) * Real.log 2) * ((n + 1 : ℝ) ^ 3) *
            (3 * Real.exp 1 * n) * (2 : ℝ) ^ (((n : ℝ) / 2) * xPatternEntropy2 p)) :=
        mul_le_mul_of_nonneg_right hguess_card hrhs_nn
    _ = 16 * (n : ℝ) ^ 4 * (1 + (n + n : ℕ) * Real.log 2) * ((n + 1 : ℝ) ^ 3) *
          (3 * Real.exp 1 * n) * (2 : ℝ) ^ (((n : ℝ) / 2) * xPatternEntropy2 p) := by ring

/-- Combined $\Sigma_3^2$-circuit top fan-in upper bound for $\mathrm{IP}_n$ at any threshold
`p ∈ [1/4, 1/2]`. -/
theorem sigmaThreeSize_ipFun_upper {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp14 : 1 / 4 ≤ p)
    (hp12 : p ≤ 1 / 2) :
    (sigmaThreeSize 2 (ipFun n) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * binEntropy2 p) +
        16 * (n : ℝ) ^ 4 * (1 + (n + n : ℕ) * Real.log 2) * ((n + 1 : ℝ) ^ 3) *
          (3 * Real.exp 1 * n) * (2 : ℝ) ^ (((n : ℝ) / 2) * xPatternEntropy2 p) := by
  have h1 : sigmaThreeSize 2 (ipFun n) = intCoverOpt (ipAcceptSet n) (ipAcceptSet n) := by
    rw [sigmaThreeSize_eq_intCoverOpt (ipFun n)]
    rfl
  have h2 : intCoverOpt (ipAcceptSet n) (ipAcceptSet n) ≤
      intCoverOpt (ipLowSet n p) (ipAcceptSet n) + intCoverOpt (ipHighSet n p) (ipAcceptSet n) := by
    have heq := ipAcceptSet_eq_union n p
    calc intCoverOpt (ipAcceptSet n) (ipAcceptSet n)
        = intCoverOpt (ipLowSet n p ∪ ipHighSet n p) (ipAcceptSet n) := by rw [← heq]
      _ ≤ intCoverOpt (ipLowSet n p) (ipAcceptSet n) +
            intCoverOpt (ipHighSet n p) (ipAcceptSet n) :=
          intCoverOpt_union_le (ipLowSet_subset n p) (ipHighSet_subset n p)
  have hcast : (sigmaThreeSize 2 (ipFun n) : ℝ) ≤
      intCoverOpt (ipLowSet n p) (ipAcceptSet n) + intCoverOpt (ipHighSet n p) (ipAcceptSet n) := by
    exact_mod_cast h1 ▸ h2
  have hlow := lemma3_cover n (by linarith) hp12
  have hhigh := lemma4_cover hn hp14 (by linarith)
  linarith

end Papers.lipics_mfcs_2023_51
