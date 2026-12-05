module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexey Semenov, Alexander Shen, Nikolay
Vereshchagin, "Kolmogorov's Last Discovery? (Kolmogorov and algorithmic statistics)",
arXiv:2303.13185 (v1), https://arxiv.org/abs/2303.13185. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2303_13185.ResourceBounded
public import PaperLib.Computability.Complexity.BlumMeasure

import PaperLib.Computability.Complexity.TimeHierarchy
import PaperLib.Computability.KolmogorovComplexity.Kraft
import TauCeti.Computability.Primrec.List

/-!
# Section 1 (Part II): Blum-Measure Plain Complexity and Gács's Busy-Beaver Functions

Formalization of the Blum-measure complexity and Busy-Beaver part of Section 1
(*Сложность с ограничениями на ресурсы*, compiled lines 94–206) of Alexey Semenov, Alexander
Shen, and Nikolay Vereshchagin, *Kolmogorov's Last Discovery? (Kolmogorov and algorithmic
statistics)* (`arXiv:2303.13185v1`), under standard Lean axioms:

- Machine-independent Blum-measure plain complexity $K^t_\Phi(x)$
  (`Papers.«arxiv-2303.13185».blumPlainComplexity`), antitonicity, stabilization, and
  $\inf_t K^t_\Phi(x) = C(x)$.
- Gács's Busy-Beaver function $B(k) = \max \{m \mid C(m) \le k\}$
  (`Papers.«arxiv-2303.13185».busyBeaver`), halting-time Busy-Beaver function
  (`Papers.«arxiv-2303.13185».busyBeaverTime`), their $O(1)$-shift equivalence, computable
  domination, stabilization of $C^{B(k)}(x)$ and $D^{B(k)}(x)$, and machine-independent
  Blum-measure invariance of $K^{B(k)}_\Phi(x)$.

## Main declarations

- `Papers.«arxiv-2303.13185».univPlainCode`, `Papers.«arxiv-2303.13185».blumPlainComplexity`,
  `Papers.«arxiv-2303.13185».blumPlainComplexity_le_natCast_iff`,
  `Papers.«arxiv-2303.13185».exists_blumPlainComplexity_eq_plainComplexity`,
  `Papers.«arxiv-2303.13185».iInf_blumPlainComplexity`.
- `Papers.«arxiv-2303.13185».busyBeaver`, `Papers.«arxiv-2303.13185».busyBeaver_zero`,
  `Papers.«arxiv-2303.13185».minUnivStep`, `Papers.«arxiv-2303.13185».busyBeaverTime`,
  `Papers.«arxiv-2303.13185».exists_busyBeaver_equiv_busyBeaverTime`.
- `Papers.«arxiv-2303.13185».exists_le_busyBeaver_of_computable`,
  `Papers.«arxiv-2303.13185».exists_le_busyBeaver_log2_of_computable`,
  `Papers.«arxiv-2303.13185».exists_computable₂_le_busyBeaver`,
  `Papers.«arxiv-2303.13185».exists_plainComplexityBounded_busyBeaver_eq`,
  `Papers.«arxiv-2303.13185».exists_plainDepth_busyBeaver_eq_zero`,
  `Papers.«arxiv-2303.13185».exists_blumPlainComplexity_busyBeaver_le`.

## Source correspondence

Corresponds to `kolmogorov-algorithmic-statistics.tex`
(Section 1, `\section{Сложность с ограничениями на ресурсы}`, lines 94–206; no `\label` macros
appear in Section 1):
- Lines 118–140: `Papers.«arxiv-2303.13185».univPlainCode`,
  `Papers.«arxiv-2303.13185».blumPlainComplexity`,
  `Papers.«arxiv-2303.13185».blumPlainComplexity_stepBlumMeasure_zero`,
  `Papers.«arxiv-2303.13185».blumPlainComplexity_le_natCast_iff`,
  `Papers.«arxiv-2303.13185».antitone_blumPlainComplexity`,
  `Papers.«arxiv-2303.13185».plainComplexity_le_blumPlainComplexity`,
  `Papers.«arxiv-2303.13185».exists_blumPlainComplexity_eq_plainComplexity`,
  `Papers.«arxiv-2303.13185».iInf_blumPlainComplexity`.
- Lines 200–206: `Papers.«arxiv-2303.13185».busyBeaver`,
  `Papers.«arxiv-2303.13185».busyBeaver_zero`, `Papers.«arxiv-2303.13185».minUnivStep`,
  `Papers.«arxiv-2303.13185».busyBeaverTime`,
  `Papers.«arxiv-2303.13185».exists_busyBeaver_equiv_busyBeaverTime`,
  `Papers.«arxiv-2303.13185».exists_le_busyBeaver_of_computable`,
  `Papers.«arxiv-2303.13185».exists_le_busyBeaver_log2_of_computable`,
  `Papers.«arxiv-2303.13185».exists_computable₂_le_busyBeaver`,
  `Papers.«arxiv-2303.13185».antitone_plainComplexityBounded_busyBeaver`,
  `Papers.«arxiv-2303.13185».antitone_plainDepth_busyBeaver`,
  `Papers.«arxiv-2303.13185».exists_plainComplexityBounded_busyBeaver_eq`,
  `Papers.«arxiv-2303.13185».exists_plainDepth_busyBeaver_eq_zero`,
  `Papers.«arxiv-2303.13185».antitone_blumPlainComplexity_busyBeaver`,
  `Papers.«arxiv-2303.13185».exists_blumPlainComplexity_busyBeaver_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_13185

open Computability PaperLib.Computability Encodable Denumerable

/-! ### 1. Machine-Independent Blum-Measure Complexity -/

section BlumPlainComplexity

private lemma iInf_subtype_length_le_iff {P : List Bool → Prop} {m : ℕ} :
    (⨅ p : {p : List Bool // P p}, (p.1.length : ℕ∞)) ≤ (m : ℕ∞) ↔
      ∃ p : List Bool, p.length ≤ m ∧ P p := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hlen, hp⟩ ↦
    (iInf_le (fun q : {q : List Bool // P q} ↦ (q.1.length : ℕ∞)) ⟨p, hp⟩).trans
      (Nat.cast_le.mpr hlen)⟩
  by_contra hno
  push Not at hno
  have hge : ((m + 1 : ℕ) : ℕ∞) ≤ ⨅ p : {p : List Bool // P p}, (p.1.length : ℕ∞) :=
    le_iInf fun ⟨p, hp⟩ ↦ Nat.cast_le.mpr (Nat.lt_of_not_ge fun hle ↦ hno p hle hp)
  exact absurd (Nat.cast_le.mp (hge.trans h)) (by omega)

/-- Chosen Kleene code representing `Computability.univPlainMachine` under `evalPlainCode`. -/
noncomputable def univPlainCode : Nat.Partrec.Code :=
  Classical.choose (exists_evalPlainCode_eq isPlainMachine_univPlainMachine)

lemma univPlainCode_def :
    univPlainCode = Classical.choose (exists_evalPlainCode_eq isPlainMachine_univPlainMachine) := by
  rfl

/-- `evalPlainCode univPlainCode` equals `Computability.univPlainMachine`. -/
@[simp, grind =] theorem evalPlainCode_univPlainCode :
    evalPlainCode univPlainCode = univPlainMachine :=
  Classical.choose_spec (exists_evalPlainCode_eq isPlainMachine_univPlainMachine)

/-- Blum-measure plain complexity $K^t_\Phi(x)$ in `ℕ∞` (`⊤` when unfulfilled). -/
noncomputable def blumPlainComplexity (Φ : Nat.Partrec.Code → ℕ →. ℕ) (t : ℕ)
    (x : List Bool) : ℕ∞ :=
  ⨅ p : {p : List Bool // x ∈ univPlainMachine p [] ∧
      ∃ s ≤ t, s ∈ Φ univPlainCode (Encodable.encode (p, ([] : List Bool)))},
    (p.1.length : ℕ∞)

lemma blumPlainComplexity_def (Φ : Nat.Partrec.Code → ℕ →. ℕ) (t : ℕ) (x : List Bool) :
    blumPlainComplexity Φ t x =
      ⨅ p : {p : List Bool // x ∈ univPlainMachine p [] ∧
          ∃ s ≤ t, s ∈ Φ univPlainCode (Encodable.encode (p, ([] : List Bool)))},
        (p.1.length : ℕ∞) := by rfl

/-- Under `Computability.stepBlumMeasure` at bound `0`, `blumPlainComplexity` equals `⊤`. -/
@[simp, grind =] theorem blumPlainComplexity_stepBlumMeasure_zero (x : List Bool) :
    blumPlainComplexity stepBlumMeasure 0 x = ⊤ := by
  have : IsEmpty {p : List Bool // x ∈ univPlainMachine p [] ∧
      ∃ s ≤ 0, s ∈ stepBlumMeasure univPlainCode (encode (p, ([] : List Bool)))} :=
    ⟨fun ⟨_, _, _, hs0, hs⟩ ↦ by have hpos := succ_le_of_mem_stepBlumMeasure hs; omega⟩
  exact iInf_of_empty _

lemma blumPlainComplexity_le_of_mem {Φ : Nat.Partrec.Code → ℕ →. ℕ} {t s : ℕ} {p x : List Bool}
    (hx : x ∈ univPlainMachine p []) (hst : s ≤ t)
    (hs : s ∈ Φ univPlainCode (Encodable.encode (p, ([] : List Bool)))) :
    blumPlainComplexity Φ t x ≤ (p.length : ℕ∞) :=
  iInf_le
    (fun q : {q : List Bool // x ∈ univPlainMachine q [] ∧
        ∃ r ≤ t, r ∈ Φ univPlainCode (Encodable.encode (q, ([] : List Bool)))} ↦
      (q.1.length : ℕ∞))
    ⟨p, hx, s, hst, hs⟩

/-- Sublevel characterization of `Papers.«arxiv-2303.13185».blumPlainComplexity` at finite
thresholds. -/
theorem blumPlainComplexity_le_natCast_iff {Φ : Nat.Partrec.Code → ℕ →. ℕ} {t m : ℕ}
    {x : List Bool} :
    blumPlainComplexity Φ t x ≤ (m : ℕ∞) ↔
      ∃ p : List Bool, p.length ≤ m ∧ x ∈ univPlainMachine p [] ∧
        ∃ s ≤ t, s ∈ Φ univPlainCode (Encodable.encode (p, ([] : List Bool))) :=
  iInf_subtype_length_le_iff

/-- `t ↦ blumPlainComplexity Φ t x` is antitone in the resource budget `t`. -/
theorem antitone_blumPlainComplexity (Φ : Nat.Partrec.Code → ℕ →. ℕ) (x : List Bool) :
    Antitone (fun t ↦ blumPlainComplexity Φ t x) :=
  fun _ _ ht ↦ le_iInf fun ⟨_, hx, _, hs, hmem⟩ ↦
    blumPlainComplexity_le_of_mem hx (hs.trans ht) hmem

/-- Unbounded `plainComplexity x` bounds `blumPlainComplexity Φ t x` from below. -/
theorem plainComplexity_le_blumPlainComplexity (Φ : Nat.Partrec.Code → ℕ →. ℕ) (t : ℕ)
    (x : List Bool) : (plainComplexity x : ℕ∞) ≤ blumPlainComplexity Φ t x :=
  le_iInf fun ⟨_, hx, _⟩ ↦ Nat.cast_le.mpr (plainComplexity_le hx)

/-- Eventual stabilization of `blumPlainComplexity Φ t x` to `(plainComplexity x : ℕ∞)` under any
Blum complexity measure `Φ`. -/
theorem exists_blumPlainComplexity_eq_plainComplexity (Φ : Nat.Partrec.Code → ℕ →. ℕ)
    [IsBlumMeasure Φ] (x : List Bool) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, blumPlainComplexity Φ t x = (plainComplexity x : ℕ∞) := by
  obtain ⟨p, hlen, hx⟩ := exists_prog_plainComplexity x
  have hx' : x ∈ evalPlainCode univPlainCode p [] := by rwa [evalPlainCode_univPlainCode]
  obtain ⟨n, hn, -⟩ := mem_evalPlainCode_iff.mp hx'
  obtain ⟨t₀, ht₀⟩ := (IsBlumMeasure.mem_dom_iff (Φ := Φ)).mpr (Part.dom_iff_mem.mpr ⟨n, hn⟩)
  refine ⟨t₀, fun t ht ↦ le_antisymm ?_ (plainComplexity_le_blumPlainComplexity Φ t x)⟩
  exact (blumPlainComplexity_le_of_mem hx ht ht₀).trans_eq (by rw [hlen])

/-- Infimum characterization `(⨅ t, blumPlainComplexity Φ t x) = (plainComplexity x : ℕ∞)`. -/
theorem iInf_blumPlainComplexity (Φ : Nat.Partrec.Code → ℕ →. ℕ) [IsBlumMeasure Φ]
    (x : List Bool) : (⨅ t : ℕ, blumPlainComplexity Φ t x) = (plainComplexity x : ℕ∞) := by
  obtain ⟨t₀, ht₀⟩ := exists_blumPlainComplexity_eq_plainComplexity Φ x
  exact le_antisymm ((iInf_le _ t₀).trans_eq (ht₀ t₀ le_rfl))
    (le_iInf fun t ↦ plainComplexity_le_blumPlainComplexity Φ t x)

end BlumPlainComplexity

/-! ### 2. Gács Busy-Beaver Functions and Blum-Measure Invariance -/

section BusyBeaver

private lemma sSup_mono_of_bddAbove {S₁ S₂ : Set ℕ} (hbdd : BddAbove S₂) (hsub : S₁ ⊆ S₂) :
    sSup S₁ ≤ sSup S₂ := by
  by_cases hne : S₁.Nonempty
  · exact csSup_le_csSup hbdd hne hsub
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le _

private lemma plainComplexity_pos (x : List Bool) : 0 < plainComplexity x := by
  obtain ⟨p, hlen, hp⟩ := exists_prog_plainComplexity x
  exact Nat.pos_of_ne_zero fun h0 ↦
    ne_nil_of_mem_univPlainMachine hp (List.eq_nil_of_length_eq_zero (hlen.trans h0))

/-- Gács's Busy-Beaver function $B(k) := \sup \{m \in \mathbb{N} \mid C(m) \le k\}$ (with finite
sublevels and `sSup ∅ = 0` when `k` is below every `plainComplexityNat m`). -/
noncomputable def busyBeaver (k : ℕ) : ℕ := sSup {m : ℕ | plainComplexityNat m ≤ k}

lemma busyBeaver_def (k : ℕ) : busyBeaver k = sSup {m : ℕ | plainComplexityNat m ≤ k} := by rfl

/-- At complexity budget `0`, no natural number has plain complexity `≤ 0`, so
`busyBeaver 0 = 0`. -/
@[simp, grind =]
theorem busyBeaver_zero : busyBeaver 0 = 0 := by
  rw [busyBeaver_def]
  have hemp : {m : ℕ | plainComplexityNat m ≤ 0} = ∅ := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
      plainComplexityNat_def]
    exact plainComplexity_pos (natAsString m)
  rw [hemp, csSup_empty, Nat.bot_eq_zero]

/-- For every `k : ℕ`, the sublevel set `{m : ℕ | plainComplexityNat m ≤ k}` is finite. -/
theorem finite_plainComplexityNat_le (k : ℕ) : {m : ℕ | plainComplexityNat m ≤ k}.Finite := by
  refine Set.Finite.of_finite_image ((finite_plainComplexity_lt (k + 1)).subset ?_)
    natAsString_injective.injOn
  rintro _ ⟨m, hm, rfl⟩
  rw [Set.mem_ofPred_eq, plainComplexityNat_def] at hm
  simp only [Set.mem_ofPred_eq]; omega

lemma bddAbove_plainComplexityNat_le (k : ℕ) : BddAbove {m : ℕ | plainComplexityNat m ≤ k} :=
  (finite_plainComplexityNat_le k).bddAbove

/-- Every `m : ℕ` with `plainComplexityNat m ≤ k` satisfies `m ≤ busyBeaver k`. -/
theorem le_busyBeaver_of_plainComplexityNat_le {m k : ℕ} (h : plainComplexityNat m ≤ k) :
    m ≤ busyBeaver k :=
  le_csSup (bddAbove_plainComplexityNat_le k) h

/-- `Papers.«arxiv-2303.13185».busyBeaver` is monotone on `ℕ`. -/
theorem monotone_busyBeaver : Monotone busyBeaver :=
  fun _ k₂ hk ↦ sSup_mono_of_bddAbove (bddAbove_plainComplexityNat_le k₂) fun _ hm ↦ hm.trans hk

/-- Attainment of `busyBeaver`: whenever `plainComplexity [] ≤ k`, `C(B(k)) ≤ k`. -/
theorem plainComplexityNat_busyBeaver_le {k : ℕ} (hk : plainComplexity [] ≤ k) :
    plainComplexityNat (busyBeaver k) ≤ k :=
  Nat.sSup_mem ⟨0, by rwa [Set.mem_ofPred_eq, plainComplexityNat_def, natAsString_zero]⟩
    (bddAbove_plainComplexityNat_le k)

lemma plainComplexityNat_busyBeaver_le_add (k : ℕ) :
    plainComplexityNat (busyBeaver k) ≤ k + plainComplexity [] := by
  by_cases hne : {m : ℕ | plainComplexityNat m ≤ k}.Nonempty
  · exact (Nat.sSup_mem hne (bddAbove_plainComplexityNat_le k)).trans (Nat.le_add_right _ _)
  · rw [busyBeaver_def, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty, Nat.bot_eq_zero,
      plainComplexityNat_def, natAsString_zero]
    exact Nat.le_add_left _ k

lemma exists_isSome_univPlainStep_of_dom {p : List Bool} (hp : (univPlainMachine p []).Dom) :
    ∃ t : ℕ, (univPlainStep p [] t).isSome = true := by
  obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hp
  obtain ⟨t, ht⟩ := mem_univPlainMachine_iff_exists_univPlainStep.mp hx
  exact ⟨t, Option.isSome_iff_exists.mpr ⟨x, ht⟩⟩

/-- Minimal step budget at which a halting program `p` produces its output in `univPlainStep`. -/
def minUnivStep (p : List Bool) (hp : (univPlainMachine p []).Dom) : ℕ :=
  Nat.find (exists_isSome_univPlainStep_of_dom hp)

lemma minUnivStep_def (p : List Bool) (hp : (univPlainMachine p []).Dom) :
    minUnivStep p hp = Nat.find (exists_isSome_univPlainStep_of_dom hp) := by rfl

lemma isSome_univPlainStep_minUnivStep (p : List Bool) (hp : (univPlainMachine p []).Dom) :
    (univPlainStep p [] (minUnivStep p hp)).isSome = true :=
  Nat.find_spec (exists_isSome_univPlainStep_of_dom hp)

/-- If `x ∈ univPlainMachine p []`, then `x ∈ univPlainStep p [] (minUnivStep p hx.fst)`. -/
theorem mem_univPlainStep_minUnivStep {p x : List Bool} (hx : x ∈ univPlainMachine p []) :
    x ∈ univPlainStep p [] (minUnivStep p hx.fst) := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (isSome_univPlainStep_minUnivStep p hx.fst)
  exact Part.mem_unique (mem_univPlainMachine_iff_exists_univPlainStep.mpr ⟨_, hz⟩) hx ▸ hz

lemma minUnivStep_le_of_mem {p x : List Bool} {t : ℕ} (hp : (univPlainMachine p []).Dom)
    (hx : x ∈ univPlainStep p [] t) : minUnivStep p hp ≤ t :=
  Nat.find_min' (exists_isSome_univPlainStep_of_dom hp) (Option.isSome_iff_exists.mpr ⟨x, hx⟩)

/-- Maximal halting step budget over all halting programs on `univPlainMachine` of length `≤ k`
(with `sSup ∅ = 0` when no program of length `≤ k` halts). -/
noncomputable def busyBeaverTime (k : ℕ) : ℕ :=
  sSup {t : ℕ | ∃ (p : List Bool) (hp : (univPlainMachine p []).Dom),
    p.length ≤ k ∧ t = minUnivStep p hp}

lemma busyBeaverTime_def (k : ℕ) :
    busyBeaverTime k = sSup {t : ℕ | ∃ (p : List Bool) (hp : (univPlainMachine p []).Dom),
      p.length ≤ k ∧ t = minUnivStep p hp} := by rfl

/-- Finiteness of the set of minimal halting times of programs of length at most `k`. -/
theorem finite_minUnivStep_length_le (k : ℕ) :
    {t : ℕ | ∃ (p : List Bool) (hp : (univPlainMachine p []).Dom),
      p.length ≤ k ∧ t = minUnivStep p hp}.Finite := by
  classical
  let g : List Bool → ℕ := fun p ↦
    if hp : (univPlainMachine p []).Dom then minUnivStep p hp else 0
  refine ((finite_length_lt (k + 1)).image g).subset ?_
  rintro _ ⟨p, hp, hlen, rfl⟩
  exact ⟨p, Nat.lt_succ_of_le hlen, by simp [g, hp]⟩

lemma bddAbove_minUnivStep_length_le (k : ℕ) :
    BddAbove {t : ℕ | ∃ (p : List Bool) (hp : (univPlainMachine p []).Dom),
      p.length ≤ k ∧ t = minUnivStep p hp} :=
  (finite_minUnivStep_length_le k).bddAbove

/-- Every halting program `p` of length `≤ k` satisfies `minUnivStep p hp ≤ busyBeaverTime k`. -/
theorem minUnivStep_le_busyBeaverTime {p : List Bool} {k : ℕ}
    (hp : (univPlainMachine p []).Dom) (hlen : p.length ≤ k) :
    minUnivStep p hp ≤ busyBeaverTime k :=
  le_csSup (bddAbove_minUnivStep_length_le k) ⟨p, hp, hlen, rfl⟩

/-- `Papers.«arxiv-2303.13185».busyBeaverTime` is monotone on `ℕ`. -/
theorem monotone_busyBeaverTime : Monotone busyBeaverTime :=
  fun _ k₂ hk ↦ sSup_mono_of_bddAbove (bddAbove_minUnivStep_length_le k₂)
    fun _ ⟨p, hp, hlen, ht⟩ ↦ ⟨p, hp, hlen.trans hk, ht⟩

private lemma exists_busyBeaverTime_le_busyBeaver :
    ∃ c₁ : ℕ, ∀ k : ℕ, busyBeaverTime k ≤ busyBeaver (k + c₁) := by
  let stepPred : (List Bool × List Bool) → ℕ →. Bool :=
    fun py t ↦ Part.some (univPlainStep py.1 [] t).isSome
  have hprim : Primrec (fun a : (List Bool × List Bool) × ℕ ↦
      (univPlainStep a.1.1 [] a.2).isSome) :=
    Primrec.option_isSome.comp (primrec_univPlainStep.comp
      (((Primrec.fst.comp Primrec.fst).pair (Primrec.const ([] : List Bool))).pair Primrec.snd))
  let M : List Bool → List Bool →. List Bool :=
    fun p y ↦ (Nat.rfind (stepPred (p, y))).map natAsString
  have hM : IsPlainMachine M := isPlainMachine_iff.mpr
    ((Partrec.rfind hprim.to_comp.partrec.to₂).map
      (computable_natAsString.comp Computable.snd).to₂)
  obtain ⟨c₁, hc₁⟩ := plainComplexity_le_of_isPlainMachine hM
  refine ⟨c₁, fun k ↦ ?_⟩
  by_cases hne : {t : ℕ | ∃ (p : List Bool) (hp : (univPlainMachine p []).Dom),
      p.length ≤ k ∧ t = minUnivStep p hp}.Nonempty
  · obtain ⟨p, hp, hlen, hEq⟩ := Nat.sSup_mem hne (bddAbove_minUnivStep_length_le k)
    change busyBeaverTime k = minUnivStep p hp at hEq
    have hrf : minUnivStep p hp ∈ Nat.rfind (stepPred (p, [])) := by
      rw [Nat.mem_rfind]
      refine ⟨Part.mem_some_iff.mpr (isSome_univPlainStep_minUnivStep p hp).symm, fun {m} hm ↦ ?_⟩
      exact Part.mem_some_iff.mpr
        (Bool.eq_false_iff.mpr (Nat.find_min (exists_isSome_univPlainStep_of_dom hp) hm)).symm
    have hcomp : plainComplexityNat (minUnivStep p hp) ≤ k + c₁ := by
      rw [plainComplexityNat_def]
      exact (hc₁ p _ (Part.mem_map natAsString hrf)).trans (Nat.add_le_add_right hlen c₁)
    exact hEq ▸ le_busyBeaver_of_plainComplexityNat_le hcomp
  · rw [busyBeaverTime_def, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le _

private lemma exists_busyBeaver_le_busyBeaverTime :
    ∃ c₂ : ℕ, ∀ k : ℕ, busyBeaver k ≤ busyBeaverTime (k + c₂) := by
  let g : List Bool × List Bool →. ℕ := fun py ↦ (univPlainMachine py.1 py.2).map List.length
  have hg : Partrec g := (isPlainMachine_iff.mp isPlainMachine_univPlainMachine).map
    (Primrec.list_length.comp Primrec.snd).to_comp.to₂
  obtain ⟨cg, hcg⟩ := Nat.Partrec.Code.exists_code.mp hg
  have hcg_eval (q : List Bool) :
      cg.eval (encode (q, ([] : List Bool))) = (univPlainMachine q []).map List.length := by
    simpa [g, Part.map_id'] using congr_fun hcg (encode (q, ([] : List Bool)))
  let cWait : Nat.Partrec.Code := Nat.Partrec.Code.comp .zero cg
  refine ⟨encode cWait + 2, fun k ↦ ?_⟩
  by_cases hne : {m : ℕ | plainComplexityNat m ≤ k}.Nonempty
  · have hmem_bb : plainComplexityNat (busyBeaver k) ≤ k :=
      Nat.sSup_mem hne (bddAbove_plainComplexityNat_le k)
    set m := busyBeaver k
    rw [plainComplexityNat_def] at hmem_bb
    obtain ⟨q, hqlen, hq⟩ := plainComplexity_le_iff.mp hmem_bb
    let p' : List Bool := true :: encodeWithIndex (encode cWait) q
    have hp'_len : p'.length ≤ k + (encode cWait + 2) := by
      simp only [p', List.length_cons, length_encodeWithIndex]; omega
    have hm_cg : m ∈ cg.eval (encode (q, ([] : List Bool))) := by
      rw [hcg_eval, Part.mem_map_iff]; exact ⟨natAsString m, hq, length_natAsString m⟩
    have h0_wait : 0 ∈ cWait.eval (encode (q, ([] : List Bool))) := by
      change 0 ∈ Part.bind (cg.eval (encode (q, ([] : List Bool)))) (fun _ ↦ Part.some 0)
      exact Part.mem_bind hm_cg (Part.mem_some 0)
    have hp'_mem : (decode (α := List Bool) 0).getD [] ∈ univPlainMachine p' [] := by
      simp only [p', univPlainMachine_true_cons, rawUnivPlain_encodeWithIndex, ofNat_encode,
        mem_evalPlainCode_iff]
      exact ⟨0, h0_wait, rfl⟩
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (isSome_univPlainStep_minUnivStep p' hp'_mem.fst)
    have hm_le : m ≤ minUnivStep p' hp'_mem.fst := by
      cases ht : minUnivStep p' hp'_mem.fst with
      | zero => rw [ht] at hz; simp at hz
      | succ t' =>
        rw [ht, univPlainStep_encodeWithIndex] at hz
        obtain ⟨v, hv, -⟩ := mem_evalPlainStep_iff.mp hz
        cases t' with
        | zero => simp [Nat.Partrec.Code.evaln] at hv
        | succ s =>
          simp only [cWait, Nat.Partrec.Code.evaln, Option.mem_def, bind,
            Option.bind_eq_some_iff, Option.guard_eq_some', exists_const] at hv
          rcases hv with ⟨_, u, hu_cg, hv_zero⟩
          obtain rfl : u = m := Part.mem_unique (Nat.Partrec.Code.evaln_sound hu_cg) hm_cg
          have hbound : m ≤ s := hv_zero.1
          omega
    exact hm_le.trans (minUnivStep_le_busyBeaverTime hp'_mem.fst hp'_len)
  · rw [busyBeaver_def, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le _

/-- Equivalence of `busyBeaver` and `busyBeaverTime` up to a uniform `O(1)` argument shift. -/
theorem exists_busyBeaver_equiv_busyBeaverTime :
    ∃ c : ℕ, ∀ k : ℕ,
      busyBeaverTime k ≤ busyBeaver (k + c) ∧ busyBeaver k ≤ busyBeaverTime (k + c) := by
  obtain ⟨c₁, hc₁⟩ := exists_busyBeaverTime_le_busyBeaver
  obtain ⟨c₂, hc₂⟩ := exists_busyBeaver_le_busyBeaverTime
  exact ⟨max c₁ c₂, fun k ↦
    ⟨(hc₁ k).trans (monotone_busyBeaver (Nat.add_le_add_left (le_max_left c₁ c₂) k)),
     (hc₂ k).trans (monotone_busyBeaverTime (Nat.add_le_add_left (le_max_right c₁ c₂) k))⟩⟩

private lemma plainComplexityNat_le_log2 :
    ∃ c : ℕ, ∀ m : ℕ, plainComplexityNat m ≤ Nat.log2 m + c := by
  obtain ⟨c₁, hc₁⟩ := plainComplexity_map_le (computable_natAsString.comp primrec_ofBits.to_comp)
  obtain ⟨c₂, hc₂⟩ := plainComplexity_le_length
  refine ⟨1 + c₂ + c₁, fun m ↦ ?_⟩
  have h₁ : plainComplexityNat m ≤ plainComplexity m.bits + c₁ := by
    rw [plainComplexityNat_def]; simpa using hc₁ m.bits
  have h₂ := hc₂ m.bits
  have h₃ := length_bits_le_log2_add_one m
  omega

/-- Computable domination: for any computable `f : ℕ → ℕ`, `f m ≤ busyBeaver (C(m) + c)`. -/
theorem exists_le_busyBeaver_of_computable {f : ℕ → ℕ} (hf : Computable f) :
    ∃ c : ℕ, ∀ m : ℕ, f m ≤ busyBeaver (plainComplexityNat m + c) := by
  obtain ⟨c, hc⟩ := plainComplexity_map_le
    (computable_natAsString.comp (hf.comp Primrec.list_length.to_comp))
  refine ⟨c, fun m ↦ le_busyBeaver_of_plainComplexityNat_le ?_⟩
  rw [plainComplexityNat_def, plainComplexityNat_def]; simpa using hc (natAsString m)

/-- Logarithmic computable domination by `busyBeaver` (with `Nat.log2 0 = 0`). -/
theorem exists_le_busyBeaver_log2_of_computable {f : ℕ → ℕ} (hf : Computable f) :
    ∃ c : ℕ, ∀ m : ℕ, f m ≤ busyBeaver (Nat.log2 m + c) := by
  obtain ⟨c₁, hc₁⟩ := exists_le_busyBeaver_of_computable hf
  obtain ⟨c₂, hc₂⟩ := plainComplexityNat_le_log2
  exact ⟨c₂ + c₁, fun m ↦ (hc₁ m).trans (monotone_busyBeaver (by have hm := hc₂ m; omega))⟩

/-- Binary computable domination by `busyBeaver` (with `Nat.log2 0 = 0`). -/
theorem exists_computable₂_le_busyBeaver {G : ℕ → ℕ → ℕ} (hG : Computable₂ G) :
    ∃ c : ℕ, ∀ a b : ℕ, G a b ≤ busyBeaver (plainComplexityNat b + 2 * Nat.log2 a + c) := by
  let M : List Bool → List Bool →. List Bool := fun u _ ↦
    (Part.ofOption (decodeWithIndex u)).bind fun lr ↦
      (univPlainMachine (lr.2.drop lr.1) []).map fun z ↦
        natAsString (G (ofBits (lr.2.take lr.1)) z.length)
  have hdrop : Computable (fun a : (List Bool × List Bool) × (ℕ × List Bool) ↦ a.2.2.drop a.2.1) :=
    (Primrec.list_drop.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to_comp
  have htake : Computable (fun a : ((List Bool × List Bool) × (ℕ × List Bool)) × List Bool ↦
      ofBits (a.1.2.2.take a.1.2.1)) :=
    (primrec_ofBits.comp (Primrec.list_take.comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to_comp
  have hout : Computable₂ (fun (a : (List Bool × List Bool) × (ℕ × List Bool)) (z : List Bool) ↦
      natAsString (G (ofBits (a.2.2.take a.2.1)) z.length)) :=
    (computable_natAsString.comp
      (hG.comp htake (Primrec.list_length.comp Primrec.snd).to_comp)).to₂
  have hM : IsPlainMachine M := isPlainMachine_iff.mpr <|
    Partrec.bind (primrec_decodeWithIndex.to_comp.comp Computable.fst).ofOption <|
      (Partrec.map (Partrec₂.comp (isPlainMachine_iff.mp isPlainMachine_univPlainMachine)
        hdrop (Computable.const ([] : List Bool))) hout).to₂
  obtain ⟨c, hc⟩ := plainComplexity_le_of_isPlainMachine hM
  refine ⟨3 + c, fun a b ↦ le_busyBeaver_of_plainComplexityNat_le ?_⟩
  obtain ⟨q, hqlen, hq⟩ := exists_prog_plainComplexity (natAsString b)
  have hmem : natAsString (G a b) ∈ M (pairStrings a.bits q) [] := by
    simp only [M, pairStrings_def, decodeWithIndex_encodeWithIndex, Part.coe_some, Part.bind_some,
      List.take_left, List.drop_left, ofBits_bits, Part.mem_map_iff]
    exact ⟨natAsString b, hq, by rw [length_natAsString]⟩
  have hle := hc (pairStrings a.bits q) (natAsString (G a b)) hmem
  rw [length_pairStrings, hqlen, ← plainComplexityNat_def, ← plainComplexityNat_def] at hle
  have hbits := length_bits_le_log2_add_one a
  omega

/-- `k ↦ plainComplexityBounded (busyBeaver k) x` is antitone in `k`. -/
theorem antitone_plainComplexityBounded_busyBeaver (x : List Bool) :
    Antitone (fun k ↦ plainComplexityBounded (busyBeaver k) x) :=
  (antitone_plainComplexityBounded x).comp_monotone monotone_busyBeaver

/-- `k ↦ plainDepth (busyBeaver k) x` is antitone in `k`. -/
theorem antitone_plainDepth_busyBeaver (x : List Bool) :
    Antitone (fun k ↦ plainDepth (busyBeaver k) x) :=
  (antitone_plainDepth x).comp_monotone monotone_busyBeaver

/-- Stabilization of `plainComplexityBounded (busyBeaver k) x` at `k ≥ plainComplexity x + c`. -/
theorem exists_plainComplexityBounded_busyBeaver_eq :
    ∃ c : ℕ, ∀ x : List Bool, ∀ k : ℕ,
      plainComplexity x + c ≤ k →
        plainComplexityBounded (busyBeaver k) x = (plainComplexity x : ℕ∞) := by
  obtain ⟨c, hc⟩ := exists_busyBeaver_equiv_busyBeaverTime
  refine ⟨c, fun x k hk ↦ le_antisymm ?_ (plainComplexity_le_plainComplexityBounded _ x)⟩
  obtain ⟨p, hplen, hp⟩ := exists_prog_plainComplexity x
  have hstep : minUnivStep p hp.fst ≤ busyBeaver k :=
    (minUnivStep_le_busyBeaverTime hp.fst hplen.le).trans
      ((hc (plainComplexity x)).1.trans (monotone_busyBeaver hk))
  exact (plainComplexityBounded_le_of_mem
    (univPlainStep_mono hstep (mem_univPlainStep_minUnivStep hp))).trans_eq (by rw [hplen])

/-- Stabilization of `k ↦ plainDepth (busyBeaver k) x` to `0` at `k ≥ plainComplexity x + c`. -/
theorem exists_plainDepth_busyBeaver_eq_zero :
    ∃ c : ℕ, ∀ x : List Bool, ∀ k : ℕ,
      plainComplexity x + c ≤ k → plainDepth (busyBeaver k) x = 0 := by
  obtain ⟨c, hc⟩ := exists_plainComplexityBounded_busyBeaver_eq
  exact ⟨c, fun x k hk ↦ plainDepth_eq_zero_iff.mpr (hc x k hk)⟩

private def maxUpTo (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => max (maxUpTo g m) (g m)

private lemma le_maxUpTo (g : ℕ → ℕ) {i m : ℕ} (hi : i < m) : g i ≤ maxUpTo g m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact (ih hlt).trans (le_max_left _ _)
    · exact le_max_right _ _

private lemma computable_maxUpTo {α : Type*} [Primcodable α] {b : α → ℕ} {g : α → ℕ → ℕ}
    (hb : Computable b) (hg : Computable₂ g) : Computable (fun a : α ↦ maxUpTo (g a) (b a)) := by
  have hstep : Computable₂ (fun (a : α) (q : ℕ × ℕ) ↦ max q.2 (g a q.1)) :=
    (Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (hg.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  refine (Computable.nat_rec hb (Computable.const 0) hstep).of_eq fun a ↦ ?_
  induction b a with
  | zero => rfl
  | succ m ih => change max _ (g a m) = max (maxUpTo (g a) m) (g a m); rw [ih]

private def wordsLengthLt : ℕ → List (List Bool)
  | 0 => []
  | n + 1 => wordsLengthLt n ++ wordsOfLength n

private lemma mem_wordsLengthLt {n : ℕ} {p : List Bool} : p ∈ wordsLengthLt n ↔ p.length < n := by
  induction n with
  | zero => simp [wordsLengthLt]
  | succ n ih => simp only [wordsLengthLt, List.mem_append, ih, mem_wordsOfLength]; omega

private lemma primrec_wordsLengthLt : Primrec wordsLengthLt := by
  refine (Primrec.nat_rec₁ ([] : List (List Bool))
    (Primrec.list_append.comp Primrec.snd (primrec_wordsOfLength.comp Primrec.fst)).to₂).of_eq
    fun n ↦ ?_
  induction n with | zero => rfl | succ n ih => simp [wordsLengthLt, ih]

private def maxEncodeProg (B : ℕ) : ℕ :=
  ((wordsLengthLt (B + 1)).map (fun p ↦ encode (p, ([] : List Bool)))).foldr max 0

private lemma primrec_maxEncodeProg : Primrec maxEncodeProg :=
  Primrec.list_foldr
    (Primrec.list_map (primrec_wordsLengthLt.comp Primrec.succ)
      (Primrec.encode.comp (Primrec.snd.pair (Primrec.const ([] : List Bool)))).to₂)
    (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

private lemma encode_le_maxEncodeProg {p : List Bool} {B : ℕ} (hp : p.length ≤ B) :
    encode (p, ([] : List Bool)) ≤ maxEncodeProg B := by
  have hmem : encode (p, ([] : List Bool)) ∈
      (wordsLengthLt (B + 1)).map (fun q ↦ encode (q, ([] : List Bool))) :=
    List.mem_map.mpr ⟨p, mem_wordsLengthLt.mpr (Nat.lt_succ_of_le hp), rfl⟩
  dsimp only [maxEncodeProg]
  generalize (wordsLengthLt (B + 1)).map (fun q ↦ encode (q, ([] : List Bool))) = L at hmem
  induction L with
  | nil => simp at hmem
  | cons a L ih =>
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact le_max_left _ _
    · exact (ih htail).trans (le_max_right _ _)

/-- `k ↦ blumPlainComplexity Φ (busyBeaver k) x` is antitone in `k`. -/
theorem antitone_blumPlainComplexity_busyBeaver (Φ : Nat.Partrec.Code → ℕ →. ℕ) (x : List Bool) :
    Antitone (fun k ↦ blumPlainComplexity Φ (busyBeaver k) x) :=
  (antitone_blumPlainComplexity Φ x).comp_monotone monotone_busyBeaver

/-- Machine-independent Blum-measure invariance of Busy-Beaver-bounded plain complexity: for any two
Blum complexity measures `Φ₁` and `Φ₂`, uniform constants `c₁ c₀ : ℕ` satisfy
`blumPlainComplexity Φ₂ (busyBeaver (k + c₁ * Nat.log2 (n + 2) + c₀)) x ≤
blumPlainComplexity Φ₁ (busyBeaver k) x` for every `n : ℕ`, `x` of length `n`, and `k : ℕ`. -/
theorem exists_blumPlainComplexity_busyBeaver_le
    (Φ₁ Φ₂ : Nat.Partrec.Code → ℕ →. ℕ) [IsBlumMeasure Φ₁] [IsBlumMeasure Φ₂] :
    ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n → ∀ k : ℕ,
      blumPlainComplexity Φ₂ (busyBeaver (k + c₁ * Nat.log2 (n + 2) + c₀)) x ≤
        blumPlainComplexity Φ₁ (busyBeaver k) x := by
  classical
  obtain ⟨πId, hπId⟩ := universal_univPlainMachine isPlainMachine_fst
  have hdom_print (z : List Bool) :
      (univPlainCode.eval (encode (πId ++ z, ([] : List Bool)))).Dom := by
    have hz : z ∈ evalPlainCode univPlainCode (πId ++ z) [] := by
      rw [evalPlainCode_univPlainCode, hπId]; exact Part.mem_some z
    obtain ⟨m, hm, -⟩ := mem_evalPlainCode_iff.mp hz
    exact Part.dom_iff_mem.mpr ⟨m, hm⟩
  let printCost : List Bool → ℕ := fun z ↦
    (Φ₂ univPlainCode (encode (πId ++ z, ([] : List Bool)))).get
      ((IsBlumMeasure.dom_iff (Φ := Φ₂) _ _).mpr (hdom_print z))
  have hcomp_printCost : Computable printCost :=
    ((IsBlumMeasure.partrec₂ (Φ := Φ₂)).comp (Computable.const univPlainCode)
      (Computable.encode.comp
        ((Primrec.list_append.comp (Primrec.const πId) Primrec.id).to_comp.pair
          (Computable.const ([] : List Bool))))).of_eq_tot (fun _ ↦ Part.get_mem _)
  let maxPrintCost : ℕ → ℕ := fun n ↦
    maxUpTo (fun i ↦ printCost ((wordsOfLength n).getD i [])) (wordsOfLength n).length
  have hcomp_maxPrint : Computable maxPrintCost := computable_maxUpTo
    (Primrec.list_length.comp primrec_wordsOfLength).to_comp
    (hcomp_printCost.comp ((Primrec.list_getD ([] : List Bool)).comp
      (primrec_wordsOfLength.comp Primrec.fst) Primrec.snd).to_comp).to₂
  obtain ⟨R, hR_comp, hR_mono, hR_rel, -⟩ := exists_computable₂_blum_relatedness Φ₁ Φ₂
  obtain ⟨N₀, hN₀⟩ := hR_rel univPlainCode
  let smallBound : Fin N₀ → ℕ := fun i ↦
    if h : (Φ₂ univPlainCode i.1).Dom then (Φ₂ univPlainCode i.1).get h else 0
  let M₀ : ℕ := Finset.univ.sup smallBound
  let G : ℕ → ℕ → ℕ := fun a b ↦
    max (maxPrintCost a) (R (maxEncodeProg (a + πId.length)) b + M₀)
  have hG_comp : Computable₂ G := by
    have henc : Computable (fun ab : ℕ × ℕ ↦ maxEncodeProg (ab.1 + πId.length)) :=
      (primrec_maxEncodeProg.comp
        (Primrec.nat_add.comp Primrec.fst (Primrec.const πId.length))).to_comp
    exact (Primrec.nat_max.to_comp.comp (hcomp_maxPrint.comp Computable.fst)
      (Primrec.nat_add.to_comp.comp (hR_comp.comp henc Computable.snd) (Computable.const M₀))).to₂
  obtain ⟨cG, hcG⟩ := exists_computable₂_le_busyBeaver hG_comp
  refine ⟨2, cG + plainComplexity [], fun n x hx k ↦ ?_⟩
  set k' := k + 2 * Nat.log2 (n + 2) + (cG + plainComplexity [])
  have hG_le : G n (busyBeaver k) ≤ busyBeaver k' := by
    have h1 := hcG n (busyBeaver k)
    have h2 := plainComplexityNat_busyBeaver_le_add k
    have hlog : Nat.log2 n ≤ Nat.log2 (n + 2) := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le hn).trans (Nat.le_add_right n 2))
    exact h1.trans (monotone_busyBeaver (by omega))
  by_cases hsmall : blumPlainComplexity Φ₁ (busyBeaver k) x ≤ ((n + πId.length : ℕ) : ℕ∞)
  · obtain ⟨m, hm_eq⟩ := WithTop.ne_top_iff_exists.mp
      (hsmall.trans_lt (WithTop.coe_lt_top (n + πId.length))).ne
    have hm_le : m ≤ n + πId.length := Nat.cast_le.mp (hm_eq ▸ hsmall)
    obtain ⟨p, hplen, hp_mem, s, hs_le, hs_mem⟩ :=
      blumPlainComplexity_le_natCast_iff.mp hm_eq.symm.le
    set inp := encode (p, ([] : List Bool))
    have hdom_eval : (univPlainCode.eval inp).Dom :=
      (IsBlumMeasure.dom_iff (Φ := Φ₁) univPlainCode inp).mp (Part.dom_iff_mem.mpr ⟨s, hs_mem⟩)
    obtain ⟨v, hv_mem⟩ := (IsBlumMeasure.mem_dom_iff (Φ := Φ₂)).mpr hdom_eval
    have hv_bound : v ≤ R inp s + M₀ := by
      by_cases hinp : inp < N₀
      · have hdom₂ : (Φ₂ univPlainCode inp).Dom := Part.dom_iff_mem.mpr ⟨v, hv_mem⟩
        have hv_eq : smallBound ⟨inp, hinp⟩ = v := by
          simp only [smallBound, hdom₂, ↓reduceDIte]
          exact Part.mem_unique (Part.get_mem hdom₂) hv_mem
        have hv_sup : v ≤ M₀ :=
          hv_eq ▸ Finset.le_sup (f := smallBound) (Finset.mem_univ (⟨inp, hinp⟩ : Fin N₀))
        omega
      · obtain ⟨u', hu'_mem, v', hv'_mem, hv'_le, -⟩ := hN₀ inp (not_lt.mp hinp) hdom_eval
        obtain rfl : u' = s := Part.mem_unique hu'_mem hs_mem
        obtain rfl : v' = v := Part.mem_unique hv'_mem hv_mem
        omega
    have hinp_le : inp ≤ maxEncodeProg (n + πId.length) :=
      encode_le_maxEncodeProg (hplen.trans hm_le)
    have hv_le_bb : v ≤ busyBeaver k' :=
      ((hv_bound.trans (Nat.add_le_add_right (hR_mono _ _ _ _ hinp_le hs_le) M₀)).trans
        (le_max_right _ _)).trans hG_le
    rw [← hm_eq]
    exact (blumPlainComplexity_le_of_mem hp_mem hv_le_bb hv_mem).trans (Nat.cast_le.mpr hplen)
  · have hge : ((n + πId.length : ℕ) : ℕ∞) ≤ blumPlainComplexity Φ₁ (busyBeaver k) x :=
      le_of_not_ge hsmall
    obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp (mem_wordsOfLength.mpr hx)
    have hgetD : (wordsOfLength n).getD i [] = x := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some, hi_eq]
    have hpc_le : printCost x ≤ busyBeaver k' := by
      have h1 : printCost x ≤ maxPrintCost n := by
        simpa only [maxPrintCost, hgetD] using
          le_maxUpTo (fun j ↦ printCost ((wordsOfLength n).getD j [])) hi_lt
      exact (h1.trans (le_max_left _ _)).trans hG_le
    have hx_print : x ∈ univPlainMachine (πId ++ x) [] := by rw [hπId]; exact Part.mem_some x
    have hlen_print : (πId ++ x).length = n + πId.length := by
      rw [List.length_append, hx, Nat.add_comm]
    exact ((blumPlainComplexity_le_of_mem hx_print hpc_le (Part.get_mem _)).trans_eq
      (by rw [hlen_print])).trans hge

end BusyBeaver

end Papers.arxiv_2303_13185

end
