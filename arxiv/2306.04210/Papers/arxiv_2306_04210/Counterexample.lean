module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Boigelot, Pascal Fontaine, Baptiste
   Vergain, "First-Order Quantification over Automata", arXiv:2306.04210,
   https://arxiv.org/abs/2306.04210. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_04210.Automata
public import Papers.arxiv_2306_04210.Logic
public import Papers.arxiv_2306_04210.Construction
import Cslib.Foundations.Data.OmegaSequence.Flatten
import Cslib.Foundations.Semantics.LTS.Execution

/-!
# Counterexample to Literal Theorem 1 (`main.tex:917-928, 762-796`)

This module constructs a minimal 5-state `ε`-free Büchi automaton `counterexampleAutomaton`
recognizing the models of the first-order formula
`φ(x₁, X₁) ≡ (∃ y, ∀ z, y < z → ¬X₁(z)) ∨ (∃ y, ∀ z, y < z → X₁(z))`
("`X₁` is eventually constant") in `(ℕ, <)`, satisfying every standing and local hypothesis of
Boigelot, Fontaine, and Vergain (`arXiv:2306.04210`), and proves that the paper's literal
construction `universalAutomaton` accepts the ultimately periodic word `01(0111)^ω` even though
`counterexampleAutomaton` admits no accepting run on any lift of `01(0111)^ω`.

This refutes both literal Theorem 1 (`main.tex:917-928`) and the literal language-equality claim
`L(A'') = L_{∀ x_i φ}` (`main.tex:797-798`). The proof step in `main.tex:992-994` fails because
`U_q = ⋃_r (L(A_{q, r}) ∩ L(A_r))` is not closed under concatenation, so interleaving words from
different cycle targets inside `(U'_{q'})^ω` can jump between incompatible accepting cycles.

## Main definitions

* `Papers.arxiv_2306_04210.eventuallyConstFormula`: formula expressing that `X₁` is eventually
  constant in `(ℕ, <)`.
* `Papers.arxiv_2306_04210.counterexampleAutomaton`: 5-state `ε`-free Büchi automaton recognizing
  `modelLang ltStructure eventuallyConstFormula`.
* `Papers.arxiv_2306_04210.counterexampleWord`: ultimately periodic word `01(0111)^ω`.

## Main results

* `Papers.arxiv_2306_04210.counterexampleAutomaton_language_eq`: exact model-language
  characterization (and standing hygiene properties: `ε`-free, valid-encoding, all states reachable
  and co-accessible, FO transitions acyclic).
* `Papers.arxiv_2306_04210.not_theorem_one_literal`: formal disproof of literal Theorem 1
  (`main.tex:917-928`) on standard Lean axioms.
* `Papers.arxiv_2306_04210.not_universalAutomaton_language_eq_literal`: formal disproof of the
  literal language equality `L(A'') = L_{∀ x_i φ}` (`main.tex:797-798`) on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_04210

open Cslib Cslib.Automata Cslib.ωSequence Filter Set
open scoped Cslib.LTS Computability

section CounterexampleDefinition

/-- Formula `φ(x₁, X₁)` in `(ℕ, <)` asserting that the second-order predicate `X₁` is eventually
constant (`(∃ y, ∀ z, y < z → ¬X₁(z)) ∨ (∃ y, ∀ z, y < z → X₁(z))`). -/
def eventuallyConstFormula : Formula ltStructure.arity 1 1 :=
  .or
    (.existsFO 1 (.forallFO 2 (.or (.not (.rel () ![1, 2])) (.not (.memSO 0 2)))))
    (.existsFO 1 (.forallFO 2 (.or (.not (.rel () ![1, 2])) (.memSO 0 2))))

/-- Semantics of `eventuallyConstFormula`: `I ⊨ φ` iff `I.so 0` is eventually false or eventually
true. -/
theorem satisfies_eventuallyConstFormula (I : Interp 1 1) :
    eventuallyConstFormula.Satisfies ltStructure I ↔
      (∃ N : ℕ, ∀ z, N < z → z ∉ I.so 0) ∨ (∃ N : ℕ, ∀ z, N < z → z ∈ I.so 0) := by
  have h21 : ∀ (J : Interp 2 1) (z : ℕ), (J.insertFO 2 z).fo 1 = J.fo 1 := fun J z ↦ by
    have : (1 : Fin 3) = (2 : Fin 3).succAbove 1 := rfl
    rw [this, Interp.insertFO_fo_succAbove]
  simp only [eventuallyConstFormula, Formula.satisfies_or, Formula.satisfies_existsFO,
    Formula.satisfies_forallFO, Formula.satisfies_not, satisfies_ltStructure_rel,
    Formula.satisfies_memSO, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Interp.insertFO_fo_same, Interp.insertFO_so, h21]
  constructor
  · rintro (⟨N, hN⟩ | ⟨N, hN⟩)
    · left
      refine ⟨N, fun z hz ↦ ?_⟩
      rcases hN z with hnotlt | hnotmem
      · exact absurd hz hnotlt
      · exact hnotmem
    · right
      refine ⟨N, fun z hz ↦ ?_⟩
      rcases hN z with hnotlt | hmem
      · exact absurd hz hnotlt
      · exact hmem
  · rintro (⟨N, hN⟩ | ⟨N, hN⟩)
    · left
      refine ⟨N, fun z ↦ ?_⟩
      by_cases hz : N < z
      · exact Or.inr (hN z hz)
      · exact Or.inl hz
    · right
      refine ⟨N, fun z ↦ ?_⟩
      by_cases hz : N < z
      · exact Or.inr (hN z hz)
      · exact Or.inl hz

/-- Minimal 5-state `ε`-free Büchi automaton recognizing `eventuallyConstFormula`.
States `0, 1, 2, 3, 4` correspond to `q₀, q₁, q₂, r₀, r₁`, with `Q₀ = {0}` and `F = {1, 3, 4}`. -/
def counterexampleAutomaton : εBuchi (Fin 5) (TapeSymbol 1 1) where
  Tr s μ t :=
    match μ with
    | none => False
    | some a =>
      match s.1, t.1 with
      | 0, 0 => a.1 0 = false
      | 0, 1 => a.1 0 = true
      | 1, 1 => a.1 0 = false ∧ a.2 0 = false
      | 1, 2 => a.1 0 = false ∧ a.2 0 = true
      | 2, 2 => a.1 0 = false
      | 2, 3 => a.1 0 = false ∧ a.2 0 = false
      | 2, 4 => a.1 0 = false ∧ a.2 0 = true
      | 3, 3 => a.1 0 = false ∧ a.2 0 = false
      | 4, 4 => a.1 0 = false ∧ a.2 0 = true
      | _, _ => False
  start := {0}
  accept := {1, 3, 4}

/-- Helper symbols for `TapeSymbol 0 1` (`0` and `1` on the second-order tape `X₁`). -/
private def ceSym0 : TapeSymbol 0 1 := (Fin.elim0, fun _ ↦ false)
private def ceSym1 : TapeSymbol 0 1 := (Fin.elim0, fun _ ↦ true)

/-- Helper symbols for `TapeSymbol 1 1` (`(x₁, X₁)`). -/
private def ceLift (b₁ b₂ : Bool) : TapeSymbol 1 1 := (fun _ ↦ b₁, fun _ ↦ b₂)

private lemma projectFO_ceLift (b₁ b₂ : Bool) :
    projectFO 0 (ceLift b₁ b₂) = if b₂ then ceSym1 else ceSym0 := by
  ext j
  · exact Fin.elim0 j
  · cases b₂ <;> simp [ceLift, ceSym0, ceSym1]

private lemma ceTr_0_1 (b : Bool) : counterexampleAutomaton.Tr 0 (some (ceLift true b)) 1 := rfl
private lemma ceTr_1_1 : counterexampleAutomaton.Tr 1 (some (ceLift false false)) 1 := ⟨rfl, rfl⟩
private lemma ceTr_1_2 : counterexampleAutomaton.Tr 1 (some (ceLift false true)) 2 := ⟨rfl, rfl⟩
private lemma ceTr_2_3 : counterexampleAutomaton.Tr 2 (some (ceLift false false)) 3 := ⟨rfl, rfl⟩
private lemma ceTr_2_4 : counterexampleAutomaton.Tr 2 (some (ceLift false true)) 4 := ⟨rfl, rfl⟩
private lemma ceTr_3_3 : counterexampleAutomaton.Tr 3 (some (ceLift false false)) 3 := ⟨rfl, rfl⟩
private lemma ceTr_4_4 : counterexampleAutomaton.Tr 4 (some (ceLift false true)) 4 := ⟨rfl, rfl⟩

/-- `counterexampleAutomaton` has no `ε`-transitions. -/
theorem counterexampleAutomaton_eps_free (s t : Fin 5) :
    ¬ counterexampleAutomaton.Tr s none t :=
  fun h ↦ h

/-- Every state of `counterexampleAutomaton` is reachable from the initial state `0`. -/
theorem counterexampleAutomaton_reachable (q : Fin 5) :
    ∃ νs, counterexampleAutomaton.MTr 0 νs q := by
  fin_cases q
  · exact ⟨[], .refl⟩
  · exact ⟨[some (ceLift true false)], .stepL (ceTr_0_1 false) .refl⟩
  · exact ⟨[some (ceLift true false), some (ceLift false true)],
      .stepL (ceTr_0_1 false) (.stepL ceTr_1_2 .refl)⟩
  · exact ⟨[some (ceLift true false), some (ceLift false true), some (ceLift false false)],
      .stepL (ceTr_0_1 false) (.stepL ceTr_1_2 (.stepL ceTr_2_3 .refl))⟩
  · exact ⟨[some (ceLift true false), some (ceLift false true), some (ceLift false true)],
      .stepL (ceTr_0_1 false) (.stepL ceTr_1_2 (.stepL ceTr_2_4 .refl))⟩

/-- Every accepting state of `counterexampleAutomaton` has an accepting self-loop, and every state
reaches an accepting state (co-accessibility). -/
theorem counterexampleAutomaton_coaccessible (q : Fin 5) :
    ∃ qF ∈ counterexampleAutomaton.accept, ∃ νs, counterexampleAutomaton.MTr q νs qF := by
  fin_cases q
  · exact ⟨1, Or.inl rfl, [some (ceLift true false)], .stepL (ceTr_0_1 false) .refl⟩
  · exact ⟨1, Or.inl rfl, [], .refl⟩
  · exact ⟨3, Or.inr (Or.inl rfl), [some (ceLift false false)], .stepL ceTr_2_3 .refl⟩
  · exact ⟨3, Or.inr (Or.inl rfl), [], .refl⟩
  · exact ⟨4, Or.inr (Or.inr rfl), [], .refl⟩

/-- No transition of `counterexampleAutomaton` associated to `x₁` appears on any cycle
(`main.tex:317-321`). -/
theorem counterexampleAutomaton_fo_acyclic (s t : Fin 5) (a : TapeSymbol 1 1)
    (htr : counterexampleAutomaton.Tr s (some a) t) (hbit : a.1 0 = true)
    (νs : List (Option (TapeSymbol 1 1))) :
    ¬ counterexampleAutomaton.MTr t νs s := by
  have hst : s = 0 ∧ t = 1 := by
    fin_cases s <;> fin_cases t <;> simp_all [counterexampleAutomaton]
  rcases hst with ⟨rfl, rfl⟩
  have hge : ∀ {x y : Fin 5} {ms : List (Option (TapeSymbol 1 1))},
      counterexampleAutomaton.MTr x ms y → x.1 ≤ y.1 := by
    intro x y ms hm
    induction hm with
    | refl => exact le_rfl
    | @stepL x μ z _ y hstep _ ih =>
      cases μ with
      | none => exact False.elim hstep
      | some c =>
        have hxz : x.1 ≤ z.1 := by
          fin_cases x <;> fin_cases z <;> simp_all [counterexampleAutomaton]
        exact le_trans hxz ih
  intro hm
  have := hge hm
  simp at this

/-- Exact language equality: `counterexampleAutomaton` recognizes precisely the models of
`eventuallyConstFormula` in `(ℕ, <)`. -/
theorem counterexampleAutomaton_language_eq :
    counterexampleAutomaton.language = modelLang ltStructure eventuallyConstFormula := by
  apply ωLanguage.mem_ext
  intro w
  rw [εBuchi.mem_language_iff, mem_modelLang_iff]
  constructor
  · rintro ⟨ss, μs, h0, ⟨_, htrans, hreads⟩, hacc⟩
    have hμs : μs = w.map some := by
      have hall : ∀ m, (μs m).isSome := fun m ↦ by
        have hstep := htrans m
        cases hm : μs m with
        | none => simp [counterexampleAutomaton, hm] at hstep
        | some _ => simp
      rcases hreads with ⟨idx, hmono, hval, hrange⟩
      have hidx_id : idx = id := by
        apply strictMono_range_eq hmono strictMono_id
        ext m; simp [hrange m (hall m)]
      subst hidx_id
      apply ωSequence.ext
      intro m
      exact hval m
    subst hμs
    have hss0 : ss 0 = 0 := h0
    have hstep_mono : ∀ m, (ss m).1 ≤ (ss (m + 1)).1 := fun m ↦ by
      have h := htrans m
      generalize h1 : ss m = a at h ⊢
      generalize h2 : ss (m + 1) = b at h ⊢
      fin_cases a <;> fin_cases b <;> simp_all [counterexampleAutomaton]
    have hmono_ss : Monotone (fun m ↦ (ss m).1) := monotone_nat_of_le_succ hstep_mono
    have hge1_zero : ∀ m, 1 ≤ (ss m).1 → (w m).1 0 = false := fun m hm ↦ by
      have h := htrans m
      generalize h1 : ss m = a at h hm ⊢
      generalize h2 : ss (m + 1) = b at h ⊢
      fin_cases a <;> fin_cases b <;> simp_all [counterexampleAutomaton]
    -- Find first time `ss` leaves `0`
    obtain ⟨m_acc, hm_acc⟩ := Frequently.exists hacc
    have hex_ne0 : ∃ m, ss m ≠ 0 := ⟨m_acc, by
      rcases hm_acc with h1 | h3 | h4
      · rw [h1]; decide
      · rw [h3]; decide
      · rw [h4]; decide⟩
    classical
    let t := Nat.find hex_ne0
    have ht_ne : ss t ≠ 0 := Nat.find_spec hex_ne0
    have ht_pos : 0 < t := by
      by_contra h
      have ht0 : t = 0 := by omega
      rw [ht0, hss0] at ht_ne
      exact ht_ne rfl
    let x := t - 1
    have hx_zero : ∀ m ≤ x, ss m = 0 := fun m hm ↦ by
      by_contra hne
      exact Nat.find_min hex_ne0 (show m < t by omega) hne
    have hbefore_false : ∀ m < x, (w m).1 0 = false := fun m hm ↦ by
      have h := htrans m
      rw [hx_zero m (by omega), hx_zero (m + 1) (by omega)] at h
      exact h
    have hstep_x := htrans x
    rw [hx_zero x le_rfl, show x + 1 = t by omega] at hstep_x
    have hst_eq1 : ss t = 1 ∧ (w x).1 0 = true := by
      have h2 := (ss t).2
      match hs : ss t with
      | ⟨0, _⟩ => exact absurd hs ht_ne
      | ⟨1, _⟩ => rw [hs] at hstep_x; exact ⟨rfl, hstep_x⟩
      | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rw [hs] at hstep_x; exact False.elim hstep_x
    have hvalid : IsValidEncoding w := by
      rw [isValidEncoding_iff]
      intro j
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      refine ⟨x, hst_eq1.2, fun m hm ↦ ?_⟩
      dsimp only at hm
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hbefore_false m hlt] at hm; simp at hm
      · have hge1 : 1 ≤ (ss m).1 := by
          have hle := hmono_ss (show t ≤ m by omega)
          dsimp only at hle
          rw [hst_eq1.1] at hle
          exact hle
        rw [hge1_zero m hge1] at hm; simp at hm
    refine ⟨decodeInterp w hvalid, ?_, encodeInterp_decodeInterp hvalid⟩
    rw [satisfies_eventuallyConstFormula]
    -- Since `(ss m).1` is monotone and ≤ 4, it stabilizes at some `q_lim ∈ {1, 3, 4}`
    have hstab : ∃ N q_lim, q_lim ∈ counterexampleAutomaton.accept ∧ ∀ m ≥ N, ss m = q_lim := by
      -- Since `ss` is monotone in `.1`, it takes at most 5 values; pick `N` maximizing `(ss m).1`
      have hbdd : ∃ K ≤ 4, (∃ m, (ss m).1 = K) ∧ ∀ m, (ss m).1 ≤ K := by
        have h4 : ∀ m, (ss m).1 ≤ 4 := fun m ↦ Nat.le_of_lt_succ (ss m).2
        by_cases h4ex : ∃ m, (ss m).1 = 4
        · exact ⟨4, le_rfl, h4ex, h4⟩
        · by_cases h3ex : ∃ m, (ss m).1 = 3
          · refine ⟨3, by omega, h3ex, fun m ↦ ?_⟩
            have := h4 m
            have : (ss m).1 ≠ 4 := fun h ↦ h4ex ⟨m, h⟩
            omega
          · by_cases h2ex : ∃ m, (ss m).1 = 2
            · refine ⟨2, by omega, h2ex, fun m ↦ ?_⟩
              have := h4 m
              have : (ss m).1 ≠ 4 := fun h ↦ h4ex ⟨m, h⟩
              have : (ss m).1 ≠ 3 := fun h ↦ h3ex ⟨m, h⟩
              omega
            · by_cases h1ex : ∃ m, (ss m).1 = 1
              · refine ⟨1, by omega, h1ex, fun m ↦ ?_⟩
                have := h4 m
                have : (ss m).1 ≠ 4 := fun h ↦ h4ex ⟨m, h⟩
                have : (ss m).1 ≠ 3 := fun h ↦ h3ex ⟨m, h⟩
                have : (ss m).1 ≠ 2 := fun h ↦ h2ex ⟨m, h⟩
                omega
              · refine ⟨0, by omega, ⟨0, by rw [hss0]; rfl⟩, fun m ↦ ?_⟩
                have := h4 m
                have : (ss m).1 ≠ 4 := fun h ↦ h4ex ⟨m, h⟩
                have : (ss m).1 ≠ 3 := fun h ↦ h3ex ⟨m, h⟩
                have : (ss m).1 ≠ 2 := fun h ↦ h2ex ⟨m, h⟩
                have : (ss m).1 ≠ 1 := fun h ↦ h1ex ⟨m, h⟩
                omega
      obtain ⟨K, _, ⟨N, hN⟩, hleK⟩ := hbdd
      have hconst : ∀ m ≥ N, ss m = ss N := fun m hm ↦ by
        apply Fin.ext
        have h1 : K ≤ (ss m).1 := hN ▸ hmono_ss hm
        have h2 : (ss m).1 ≤ K := hleK m
        omega
      obtain ⟨m', hm'_ge, hm'_acc⟩ := (frequently_atTop.mp hacc) N
      rw [hconst m' hm'_ge] at hm'_acc
      exact ⟨N, ss N, hm'_acc, hconst⟩
    obtain ⟨N, q_lim, hqlim_acc, hconst⟩ := hstab
    rcases hqlim_acc with rfl | rfl | rfl
    · left
      refine ⟨N, fun z hz ↦ ?_⟩
      rw [mem_decodeInterp_so_iff]
      have h := htrans z
      rw [hconst z (by omega), hconst (z + 1) (by omega)] at h
      simp [counterexampleAutomaton] at h
      simp [h.2]
    · left
      refine ⟨N, fun z hz ↦ ?_⟩
      rw [mem_decodeInterp_so_iff]
      have h := htrans z
      rw [hconst z (by omega), hconst (z + 1) (by omega)] at h
      simp [counterexampleAutomaton] at h
      simp [h.2]
    · right
      refine ⟨N, fun z hz ↦ ?_⟩
      rw [mem_decodeInterp_so_iff]
      have h := htrans z
      rw [hconst z (by omega), hconst (z + 1) (by omega)] at h
      exact h.2
  · rintro ⟨I, hsat, rfl⟩
    rw [satisfies_eventuallyConstFormula] at hsat
    let x := I.fo 0
    have hbit_x : (encodeInterp I x).1 0 = true := by simp [x]
    have hbit_ne : ∀ m ≠ x, (encodeInterp I m).1 0 = false := fun m hm ↦ by simp [x, hm]
    rcases hsat with ⟨N, hN⟩ | ⟨N, hN⟩
    · -- Eventually `false`: either no `1` strictly after `x` (stay in `1`), or a `1` at `y > x`
      -- (go `1 → 2` at the first such `y`, then `2 → 3` at `max (N + 1) (y + 1)`).
      by_cases hex1 : ∃ y > x, y ∈ I.so 0
      · classical
        let y := Nat.find hex1
        have hy_gt : x < y := (Nat.find_spec hex1).1
        have hy_mem : y ∈ I.so 0 := (Nat.find_spec hex1).2
        have hno_before : ∀ m, x < m → m < y → m ∉ I.so 0 := fun m hm1 hm2 hmem ↦
          Nat.find_min hex1 hm2 ⟨hm1, hmem⟩
        let M := max (N + 1) (y + 1)
        let ss : ωSequence (Fin 5) := ωSequence.mk fun m ↦
          if m ≤ x then 0
          else if m ≤ y then 1
          else if m ≤ M then 2
          else 3
        refine ⟨ss, (encodeInterp I).map some, ?_, ⟨rfl, fun m ↦ ?_, readsWord_map_some _⟩, ?_⟩
        · change ss 0 = 0; simp [ss]
        · change counterexampleAutomaton.Tr (ss m) (some (encodeInterp I m)) (ss (m + 1))
          by_cases h1 : m < x
          · have hs1 : ss m = 0 := by simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
            have hs2 : ss (m + 1) = 0 := by
              simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
            rw [hs1, hs2]; exact hbit_ne m (by omega)
          · by_cases h2 : m = x
            · subst h2
              have hs1 : ss x = 0 := by
                simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
              have hs2 : ss (x + 1) = 1 := by
                simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
              rw [hs1, hs2]; exact hbit_x
            · by_cases h3 : m < y
              · have hs1 : ss m = 1 := by
                  simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
                have hs2 : ss (m + 1) = 1 := by
                  simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
                rw [hs1, hs2]
                refine ⟨hbit_ne m (by omega), ?_⟩
                cases hb : (encodeInterp I m).2 0
                · rfl
                · exact absurd ((encodeInterp_so_eq_true_iff I m 0).mp hb)
                    (hno_before m (by omega) h3)
              · by_cases h4 : m = y
                · subst h4
                  have hs1 : ss y = 1 := by
                    simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
                  have hs2 : ss (y + 1) = 2 := by
                    simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
                  rw [hs1, hs2]
                  exact ⟨hbit_ne y (by omega), (encodeInterp_so_eq_true_iff I y 0).mpr hy_mem⟩
                · by_cases h5 : m < M
                  · have hs1 : ss m = 2 := by
                      simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
                    have hs2 : ss (m + 1) = 2 := by
                      simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
                    rw [hs1, hs2]; exact hbit_ne m (by omega)
                  · by_cases h6 : m = M
                    · subst h6
                      have hs1 : ss M = 2 := by
                        simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
                      have hs2 : ss (M + 1) = 3 := by
                        simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
                      rw [hs1, hs2]
                      refine ⟨hbit_ne M (by omega), ?_⟩
                      cases hb : (encodeInterp I M).2 0
                      · rfl
                      · exact absurd ((encodeInterp_so_eq_true_iff I M 0).mp hb) (hN M (by omega))
                    · have hs1 : ss m = 3 := by
                        simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
                      have hs2 : ss (m + 1) = 3 := by
                        simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
                      rw [hs1, hs2]
                      refine ⟨hbit_ne m (by omega), ?_⟩
                      cases hb : (encodeInterp I m).2 0
                      · rfl
                      · exact absurd ((encodeInterp_so_eq_true_iff I m 0).mp hb) (hN m (by omega))
        · rw [frequently_atTop]
          intro m
          refine ⟨max m (M + 1), le_max_left _ _, Or.inr (Or.inl ?_)⟩
          simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
      · push Not at hex1
        let ss : ωSequence (Fin 5) := ωSequence.mk fun m ↦ if m ≤ x then 0 else 1
        refine ⟨ss, (encodeInterp I).map some, ?_, ⟨rfl, fun m ↦ ?_, readsWord_map_some _⟩, ?_⟩
        · change ss 0 = 0; simp [ss]
        · change counterexampleAutomaton.Tr (ss m) (some (encodeInterp I m)) (ss (m + 1))
          by_cases h1 : m < x
          · have hs1 : ss m = 0 := by simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
            have hs2 : ss (m + 1) = 0 := by
              simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
            rw [hs1, hs2]; exact hbit_ne m (by omega)
          · by_cases h2 : m = x
            · subst h2
              have hs1 : ss x = 0 := by
                simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
              have hs2 : ss (x + 1) = 1 := by
                simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
              rw [hs1, hs2]; exact hbit_x
            · have hs1 : ss m = 1 := by
                simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
              have hs2 : ss (m + 1) = 1 := by
                simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
              rw [hs1, hs2]
              refine ⟨hbit_ne m (by omega), ?_⟩
              cases hb : (encodeInterp I m).2 0
              · rfl
              · exact absurd ((encodeInterp_so_eq_true_iff I m 0).mp hb) (hex1 m (by omega))
        · rw [frequently_atTop]
          intro m
          refine ⟨max m (x + 1), le_max_left _ _, Or.inl ?_⟩
          simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
    · -- Eventually `true`: `y := first m > x with m ∈ I.so 0` exists (since `max x N + 1` works)
      have hex1 : ∃ y > x, y ∈ I.so 0 :=
        ⟨max x N + 1, by omega, hN (max x N + 1) (by omega)⟩
      classical
      let y := Nat.find hex1
      have hy_gt : x < y := (Nat.find_spec hex1).1
      have hy_mem : y ∈ I.so 0 := (Nat.find_spec hex1).2
      have hno_before : ∀ m, x < m → m < y → m ∉ I.so 0 := fun m hm1 hm2 hmem ↦
        Nat.find_min hex1 hm2 ⟨hm1, hmem⟩
      let M := max (N + 1) (y + 1)
      let ss : ωSequence (Fin 5) := ωSequence.mk fun m ↦
        if m ≤ x then 0
        else if m ≤ y then 1
        else if m ≤ M then 2
        else 4
      refine ⟨ss, (encodeInterp I).map some, ?_, ⟨rfl, fun m ↦ ?_, readsWord_map_some _⟩, ?_⟩
      · change ss 0 = 0; simp [ss]
      · change counterexampleAutomaton.Tr (ss m) (some (encodeInterp I m)) (ss (m + 1))
        by_cases h1 : m < x
        · have hs1 : ss m = 0 := by simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
          have hs2 : ss (m + 1) = 0 := by
            simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
          rw [hs1, hs2]; exact hbit_ne m (by omega)
        · by_cases h2 : m = x
          · subst h2
            have hs1 : ss x = 0 := by simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
            have hs2 : ss (x + 1) = 1 := by
              simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
            rw [hs1, hs2]; exact hbit_x
          · by_cases h3 : m < y
            · have hs1 : ss m = 1 := by
                simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
              have hs2 : ss (m + 1) = 1 := by
                simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
              rw [hs1, hs2]
              refine ⟨hbit_ne m (by omega), ?_⟩
              cases hb : (encodeInterp I m).2 0
              · rfl
              · exact absurd ((encodeInterp_so_eq_true_iff I m 0).mp hb)
                  (hno_before m (by omega) h3)
            · by_cases h4 : m = y
              · subst h4
                have hs1 : ss y = 1 := by
                  simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
                have hs2 : ss (y + 1) = 2 := by
                  simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
                rw [hs1, hs2]
                exact ⟨hbit_ne y (by omega), (encodeInterp_so_eq_true_iff I y 0).mpr hy_mem⟩
              · by_cases h5 : m < M
                · have hs1 : ss m = 2 := by
                    simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
                  have hs2 : ss (m + 1) = 2 := by
                    simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
                  rw [hs1, hs2]; exact hbit_ne m (by omega)
                · by_cases h6 : m = M
                  · subst h6
                    have hs1 : ss M = 2 := by
                      simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
                    have hs2 : ss (M + 1) = 4 := by
                      simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
                    rw [hs1, hs2]
                    exact ⟨hbit_ne M (by omega),
                      (encodeInterp_so_eq_true_iff I M 0).mpr (hN M (by omega))⟩
                  · have hs1 : ss m = 4 := by
                      simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
                    have hs2 : ss (m + 1) = 4 := by
                      simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
                    rw [hs1, hs2]
                    exact ⟨hbit_ne m (by omega),
                      (encodeInterp_so_eq_true_iff I m 0).mpr (hN m (by omega))⟩
      · rw [frequently_atTop]
        intro m
        refine ⟨max m (M + 1), le_max_left _ _, Or.inr (Or.inr ?_)⟩
        simp only [ss, get_fun]; split_ifs <;> first | rfl | omega

/-- The ultimately periodic counterexample word `01(0111)^ω` over `TapeSymbol 0 1`. -/
def counterexampleWord : ωSequence (TapeSymbol 0 1) :=
  [ceSym0, ceSym1] ++ω omegaRepeat [ceSym0, ceSym1, ceSym1, ceSym1] (by simp)

/-- `counterexampleWord` is ultimately periodic. -/
theorem counterexampleWord_isUltimatelyPeriodic : IsUltimatelyPeriodic counterexampleWord :=
  isUltimatelyPeriodic_iff.mpr ⟨[ceSym0, ceSym1], [ceSym0, ceSym1, ceSym1, ceSym1], by simp, rfl⟩

/-- `counterexampleWord` is accepted by the paper's literal universal-quantification automaton
`universalAutomaton counterexampleAutomaton 0`. -/
theorem counterexampleWord_mem_universalAutomaton :
    counterexampleWord ∈ (universalAutomaton counterexampleAutomaton 0).language := by
  let S₀ : NonemptySubset (Fin 5) := ⟨{0}, ⟨0, rfl⟩⟩
  let S₁ : NonemptySubset (Fin 5) := ⟨{0, 1}, ⟨0, Or.inl rfl⟩⟩
  let q' : NonemptySubset (Fin 5) := ⟨{0, 1, 2}, ⟨0, Or.inl rfl⟩⟩
  have hS₀_start : S₀ ∈ (subsetAutomaton counterexampleAutomaton 0).start := by
    rw [mem_subsetAutomaton_start_iff]
    intro q hq; exact hq
  have hq'_acc : (q'.val ∩ counterexampleAutomaton.accept).Nonempty :=
    ⟨1, Or.inr (Or.inl rfl), Or.inl rfl⟩
  -- Transitions in `subsetAutomaton counterexampleAutomaton 0`
  have htr_S0_S1 : (subsetAutomaton counterexampleAutomaton 0).Tr S₀ (some ceSym0) S₁ := by
    rw [subsetAutomaton_tr_some_iff]
    refine ⟨{(0, ceLift false false, 0), (0, ceLift true false, 1)}, ?_, ?_, ?_, ?_, ?_⟩
    · rintro t (rfl | rfl) <;> rfl
    · ext q; simp [S₀]
    · ext q; simp [S₁]
    · rintro t (rfl | rfl) <;> exact projectFO_ceLift _ _
    · refine ⟨(0, ceLift true false, 1), ⟨Or.inr rfl, rfl⟩, ?_⟩
      rintro t ⟨rfl | rfl, hbit⟩
      · simp [ceLift] at hbit
      · rfl
  have htr_S1_q' : (subsetAutomaton counterexampleAutomaton 0).Tr S₁ (some ceSym1) q' := by
    rw [subsetAutomaton_tr_some_iff]
    refine ⟨{(0, ceLift false true, 0), (0, ceLift true true, 1), (1, ceLift false true, 2)},
      ?_, ?_, ?_, ?_, ?_⟩
    · rintro t (rfl | rfl | rfl)
      · rfl
      · rfl
      · exact ⟨rfl, rfl⟩
    · ext q; simp [S₁]
    · ext q; simp [q']
    · rintro t (rfl | rfl | rfl) <;> exact projectFO_ceLift _ _
    · refine ⟨(0, ceLift true true, 1), ⟨Or.inr (Or.inl rfl), rfl⟩, ?_⟩
      rintro t ⟨rfl | rfl | rfl, hbit⟩
      · simp [ceLift] at hbit
      · rfl
      · simp [ceLift] at hbit
  have htr_q'_0 : (subsetAutomaton counterexampleAutomaton 0).Tr q' (some ceSym0) q' := by
    rw [subsetAutomaton_tr_some_iff]
    refine ⟨{(0, ceLift false false, 0), (0, ceLift true false, 1), (1, ceLift false false, 1),
      (2, ceLift false false, 2)}, ?_, ?_, ?_, ?_, ?_⟩
    · rintro t (rfl | rfl | rfl | rfl)
      · rfl
      · rfl
      · exact ⟨rfl, rfl⟩
      · rfl
    · ext q; simp [q']
    · ext q; simp [q']
    · rintro t (rfl | rfl | rfl | rfl) <;> exact projectFO_ceLift _ _
    · refine ⟨(0, ceLift true false, 1), ⟨Or.inr (Or.inl rfl), rfl⟩, ?_⟩
      rintro t ⟨rfl | rfl | rfl | rfl, hbit⟩
      · simp [ceLift] at hbit
      · rfl
      · simp [ceLift] at hbit
      · simp [ceLift] at hbit
  have htr_q'_1 : (subsetAutomaton counterexampleAutomaton 0).Tr q' (some ceSym1) q' := by
    rw [subsetAutomaton_tr_some_iff]
    refine ⟨{(0, ceLift false true, 0), (0, ceLift true true, 1), (1, ceLift false true, 2),
      (2, ceLift false true, 2)}, ?_, ?_, ?_, ?_, ?_⟩
    · rintro t (rfl | rfl | rfl | rfl)
      · rfl
      · rfl
      · exact ⟨rfl, rfl⟩
      · rfl
    · ext q; simp [q']
    · ext q; simp [q']
    · rintro t (rfl | rfl | rfl | rfl) <;> exact projectFO_ceLift _ _
    · refine ⟨(0, ceLift true true, 1), ⟨Or.inr (Or.inl rfl), rfl⟩, ?_⟩
      rintro t ⟨rfl | rfl | rfl | rfl, hbit⟩
      · simp [ceLift] at hbit
      · rfl
      · simp [ceLift] at hbit
      · simp [ceLift] at hbit
  -- `[ceSym0] ∈ langU' counterexampleAutomaton 0 q'`
  have h0_mem : [ceSym0] ∈ langU' counterexampleAutomaton 0 q' := by
    rw [mem_langU'_iff]
    refine ⟨((subsetAutomaton counterexampleAutomaton 0).mem_pairLang_iff q' q' [ceSym0]).mpr
      ⟨[some ceSym0], rfl, .stepL htr_q'_0 .refl⟩, fun q hq ↦ ?_⟩
    rw [mem_langU_iff]
    rcases hq with rfl | rfl | rfl
    · refine ⟨1, (mem_pairProjLang_iff _ _ _ _ _).mpr ⟨[some (ceLift true false)],
          .stepL (ceTr_0_1 false) .refl, by simp [List.reduceOption, projectFO_ceLift]⟩,
        (mem_cycleLang_iff _ _ _ _).mpr ⟨by simp, 1, Or.inl rfl, [some (ceLift false false)], [],
          .stepL ceTr_1_1 .refl, .refl, by simp [List.reduceOption, projectFO_ceLift]⟩⟩
    · refine ⟨1, (mem_pairProjLang_iff _ _ _ _ _).mpr ⟨[some (ceLift false false)],
          .stepL ceTr_1_1 .refl, by simp [List.reduceOption, projectFO_ceLift]⟩,
        (mem_cycleLang_iff _ _ _ _).mpr ⟨by simp, 1, Or.inl rfl, [some (ceLift false false)], [],
          .stepL ceTr_1_1 .refl, .refl, by simp [List.reduceOption, projectFO_ceLift]⟩⟩
    · refine ⟨3, (mem_pairProjLang_iff _ _ _ _ _).mpr ⟨[some (ceLift false false)],
          .stepL ceTr_2_3 .refl, by simp [List.reduceOption, projectFO_ceLift]⟩,
        (mem_cycleLang_iff _ _ _ _).mpr ⟨by simp, 3, Or.inr (Or.inl rfl),
          [some (ceLift false false)], [], .stepL ceTr_3_3 .refl, .refl,
          by simp [List.reduceOption, projectFO_ceLift]⟩⟩
  -- `[ceSym1, ceSym1, ceSym1] ∈ langU' counterexampleAutomaton 0 q'`
  have h111_mem : [ceSym1, ceSym1, ceSym1] ∈ langU' counterexampleAutomaton 0 q' := by
    rw [mem_langU'_iff]
    refine ⟨((subsetAutomaton counterexampleAutomaton 0).mem_pairLang_iff q' q' _).mpr
      ⟨[some ceSym1, some ceSym1, some ceSym1], rfl,
        .stepL htr_q'_1 (.stepL htr_q'_1 (.stepL htr_q'_1 .refl))⟩, fun q hq ↦ ?_⟩
    rw [mem_langU_iff]
    have hcyc4 : [ceSym1, ceSym1, ceSym1] ∈ cycleLang counterexampleAutomaton 0 4 :=
      (mem_cycleLang_iff _ _ _ _).mpr ⟨by simp, 4, Or.inr (Or.inr rfl),
        [some (ceLift false true), some (ceLift false true), some (ceLift false true)], [],
        .stepL ceTr_4_4 (.stepL ceTr_4_4 (.stepL ceTr_4_4 .refl)), .refl,
        by simp [List.reduceOption, projectFO_ceLift]⟩
    rcases hq with rfl | rfl | rfl
    · refine ⟨4, (mem_pairProjLang_iff _ _ _ _ _).mpr
        ⟨[some (ceLift true true), some (ceLift false true), some (ceLift false true)],
          .stepL (ceTr_0_1 true) (.stepL ceTr_1_2 (.stepL ceTr_2_4 .refl)),
          by simp [List.reduceOption, projectFO_ceLift]⟩, hcyc4⟩
    · refine ⟨4, (mem_pairProjLang_iff _ _ _ _ _).mpr
        ⟨[some (ceLift false true), some (ceLift false true), some (ceLift false true)],
          .stepL ceTr_1_2 (.stepL ceTr_2_4 (.stepL ceTr_4_4 .refl)),
          by simp [List.reduceOption, projectFO_ceLift]⟩, hcyc4⟩
    · refine ⟨4, (mem_pairProjLang_iff _ _ _ _ _).mpr
        ⟨[some (ceLift false true), some (ceLift false true), some (ceLift false true)],
          .stepL ceTr_2_4 (.stepL ceTr_4_4 (.stepL ceTr_4_4 .refl)),
          by simp [List.reduceOption, projectFO_ceLift]⟩, hcyc4⟩
  -- Assemble the acceptance witness for `counterexampleWord` in `universalAutomaton`
  rw [mem_universalAutomaton_language_iff]
  refine ⟨q', hq'_acc, S₀, hS₀_start, [ceSym0, ceSym1],
    ((subsetAutomaton counterexampleAutomaton 0).mem_pairLang_iff S₀ q' _).mpr
      ⟨[some ceSym0, some ceSym1], rfl, .stepL htr_S0_S1 (.stepL htr_S1_q' .refl)⟩,
    omegaRepeat [ceSym0, ceSym1, ceSym1, ceSym1] (by simp), ?_, rfl⟩
  let us : ωSequence (List (TapeSymbol 0 1)) :=
    ωSequence.mk fun m ↦ if m % 2 = 0 then [ceSym0] else [ceSym1, ceSym1, ceSym1]
  have hus_mem : ∀ m, us m ∈ langU' counterexampleAutomaton 0 q' ∧ us m ≠ [] := fun m ↦ by
    dsimp [us]
    split_ifs
    · exact ⟨h0_mem, by simp⟩
    · exact ⟨h111_mem, by simp⟩
  have hflat : us.flatten = omegaRepeat [ceSym0, ceSym1, ceSym1, ceSym1] (by simp) := by
    have hpos : ∀ m, 0 < (us m).length := fun m ↦ by
      dsimp [us]; split_ifs <;> simp
    have hcum_even : ∀ r, us.cumLen (2 * r) = 4 * r := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, cumLen_succ, cumLen_succ, ih]
        have h1 : (us (2 * r)).length = 1 := by simp [us]
        have h2 : (us (2 * r + 1)).length = 3 := by simp [us]
        omega
    apply ωSequence.ext
    intro n
    let r := n / 4
    let rem := n % 4
    have hn_eq : n = 4 * r + rem := by omega
    rw [omegaRepeat_get]
    have hlen4 : [ceSym0, ceSym1, ceSym1, ceSym1].length = 4 := rfl
    change us.flatten n = [ceSym0, ceSym1, ceSym1, ceSym1][rem]'(by rw [hlen4]; omega)
    by_cases hrem : rem = 0
    · have hlt1 : 0 < (us (2 * r)).length := by simp [us]
      have heq : us.flatten n = (us (2 * r))[0]'hlt1 := by
        have hsum : us.cumLen (2 * r) + 0 = n := by rw [hcum_even r]; omega
        conv_lhs => rw [← hsum]
        exact flatten_get_add us hlt1 hpos
      rw [heq]
      simp [us, hrem]
    · have hmod_odd : (2 * r + 1) % 2 ≠ 0 := by omega
      have hcum_odd : us.cumLen (2 * r + 1) = 4 * r + 1 := by
        rw [cumLen_succ, hcum_even r]
        have h1 : (us (2 * r)).length = 1 := by simp [us]
        omega
      have hlt3 : rem - 1 < (us (2 * r + 1)).length := by
        have h2 : (us (2 * r + 1)).length = 3 := by simp [us]
        omega
      have heq : us.flatten n = (us (2 * r + 1))[rem - 1]'hlt3 := by
        have hsum : us.cumLen (2 * r + 1) + (rem - 1) = n := by rw [hcum_odd]; omega
        conv_lhs => rw [← hsum]
        exact flatten_get_add us hlt3 hpos
      rw [heq]
      have hrem_cases : rem = 1 ∨ rem = 2 ∨ rem = 3 := by omega
      rcases hrem_cases with h | h | h <;> simp [us, h]
  exact ωLanguage.mem_omegaPow.mpr ⟨us, hflat, hus_mem⟩

/-- `counterexampleAutomaton` admits no accepting run on any lift of `counterexampleWord` (for any
position `n : ℕ`), because `counterexampleWord` contains infinitely many `0`s and infinitely many
`1`s. -/
theorem counterexampleWord_not_hasRunAt (n : ℕ) :
    ¬ HasRunAt counterexampleAutomaton 0 n counterexampleWord := by
  rw [hasRunAt_iff]
  rintro ⟨w, hproj, _, hw_lang⟩
  rw [counterexampleAutomaton_language_eq, mem_modelLang_iff] at hw_lang
  rcases hw_lang with ⟨I, hsat, rfl⟩
  rw [satisfies_eventuallyConstFormula] at hsat
  have hbit_eq : ∀ m, (encodeInterp I m).2 0 = (counterexampleWord m).2 0 := fun m ↦ by
    have h := congrArg (fun f ↦ (f m).2 0) hproj
    simpa using h
  rcases hsat with ⟨N, hN⟩ | ⟨N, hN⟩
  · -- At `z = 2 + 4 * (N + 1) + 1 > N`, `counterexampleWord z` has `X₁(z) = true`
    let z := 2 + 4 * (N + 1) + 1
    have hz_gt : N < z := by dsimp [z]; omega
    have hz_true : (counterexampleWord z).2 0 = true := by
      dsimp [counterexampleWord, z]
      rw [get_append_right' (by simp; omega)]
      simp [omegaRepeat_get, ceSym1]
    have hmem : z ∈ I.so 0 :=
      (encodeInterp_so_eq_true_iff I z 0).mp ((hbit_eq z).trans hz_true)
    exact hN z hz_gt hmem
  · -- At `z = 2 + 4 * (N + 1) > N`, `counterexampleWord z` has `X₁(z) = false`
    let z := 2 + 4 * (N + 1)
    have hz_gt : N < z := by dsimp [z]; omega
    have hz_false : (counterexampleWord z).2 0 = false := by
      dsimp [counterexampleWord, z]
      rw [get_append_right' (by simp)]
      simp [omegaRepeat_get, ceSym0]
    have hnotmem : z ∉ I.so 0 := by
      intro hmem
      have htrue := (encodeInterp_so_eq_true_iff I z 0).mpr hmem
      rw [hbit_eq z, hz_false] at htrue
      simp at htrue
    exact hnotmem (hN z hz_gt)

/-- Formal disproof of literal Theorem 1 (`main.tex:917-928`) under all standing hypotheses
(finite-state `ε`-free automaton recognizing `L_φ`, valid encodings, reachable and co-accessible
states, acyclic FO transitions, ultimately periodic word): there exist `A` and an ultimately
periodic `w'' ∈ L(A'')` with no accepting run of `A` lifting `w''`. -/
theorem not_theorem_one_literal :
    ¬ (∀ (Q : Type) [Finite Q] (k l : ℕ) (i : Fin (k + 1))
        (A : εBuchi Q (TapeSymbol (k + 1) l)) (φ : Formula ltStructure.arity (k + 1) l),
        A.language = modelLang ltStructure φ →
        (∀ s t, ¬ A.Tr s none t) →
        ∀ w'' : ωSequence (TapeSymbol k l),
          IsUltimatelyPeriodic w'' →
          w'' ∈ (universalAutomaton A i).language →
          ∀ n, HasRunAt A i n w'') := by
  intro h
  exact counterexampleWord_not_hasRunAt 0
    (h (Fin 5) 0 1 0 counterexampleAutomaton eventuallyConstFormula
      counterexampleAutomaton_language_eq counterexampleAutomaton_eps_free
      counterexampleWord counterexampleWord_isUltimatelyPeriodic
      counterexampleWord_mem_universalAutomaton 0)

/-- Formal disproof of the paper's literal language-equality claim `L(A'') = L_{∀ x_i φ}`
(`main.tex:797-798`). -/
theorem not_universalAutomaton_language_eq_literal :
    (universalAutomaton counterexampleAutomaton 0).language ≠
      modelLang ltStructure (.forallFO 0 eventuallyConstFormula) := by
  intro heq
  have hmem : counterexampleWord ∈ modelLang ltStructure (.forallFO 0 eventuallyConstFormula) :=
    heq ▸ counterexampleWord_mem_universalAutomaton
  rw [modelLang_forallFO_eq_iInf] at hmem
  have h0 := (mem_modelSliceLang_iff ltStructure 0 eventuallyConstFormula 0).mp
    ((ωLanguage.mem_iInf.mp hmem) 0)
  rcases h0 with ⟨I, hI_mem, hI_eq⟩
  exact counterexampleWord_not_hasRunAt 0
    ((hasRunAt_iff counterexampleAutomaton 0 0 counterexampleWord).mpr
      ⟨encodeInterp (I.insertFO 0 0), by rw [map_projectFO_encodeInterp_insertFO, hI_eq],
        by simp, counterexampleAutomaton_language_eq.symm ▸ hI_mem⟩)

end CounterexampleDefinition

end Papers.arxiv_2306_04210
