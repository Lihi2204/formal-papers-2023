module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Grobler, Sebastian Siebertz,
   "Büchi-like characterizations for Parikh-recognizable omega-languages", arXiv:2302.04087,
   https://arxiv.org/abs/2302.04087. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04087.Example3
public import Papers.arxiv_2302_04087.LimitReach
public import Papers.arxiv_2302_04087.LRegPACounterexamples
public import Papers.arxiv_2302_04087.Section3

import Cslib.Foundations.Data.OmegaSequence.Flatten
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6: Separating Examples, Hierarchy Overview, and Non-Vacuity Witnesses

This module formalizes **Observation 6.1** (`main.tex:769-776`), the hierarchy inclusions and
incomparabilities summarized in **Figure 2** (`fig:overview`, `main.tex:720-767`), and concrete
unconditional non-degenerate joint non-vacuity witnesses for the automaton classes of the paper:
- `exists_rpa_not_lregpa` (Observation 6.1(1)): `{a^n b^n | n ≥ 0} {a}^ω ∈ 𝓛_RPA \ 𝓛_{Reg, PA}^ω`;
- `isLPAPA_of_isLRegPA`, `exists_lpapa_not_lregpa` (Observation 6.1(2)):
  `𝓛_{Reg, PA}^ω ⊊ 𝓛_{PA, PA}^ω`, witnessed by `{a^n b^n | n ≥ 1} {c^n d^n | n ≥ 1}^ω`;
- `isLRegPA_of_isLRegReg`, `isLRegPA_omegaPow_of_isParikhRecognizable`,
  `exists_lregpa_not_ppba_not_omegaRegular` (Observation 6.1(3)):
  `𝓛_{Reg, Reg}^ω ⊆ 𝓛_{Reg, PA}^ω` and `{a^n b^n | n ≥ 1}^ω ∈ 𝓛_{Reg, PA}^ω \ (𝓛_PPBA ∪ ω-Reg)`;
- Figure 2 overview corollaries (`isLSPBA_of_isLPAPA`, `omegaRegular_ssubset_rpba`,
  `omegaRegular_ssubset_lregpa`, `lregpa_ssubset_lpapa`, `rpa_incomparable_omegaRegular`,
  `rpa_incomparable_lregpa`, `ppba_incomparable_lregpa`);
- Non-degenerate joint non-vacuity witnesses (`nonvacuous_hasLeafAccepting_hasUniqueLeafEntry`,
  `nonvacuous_multiInit_lregpa`, `nonvacuous_gba_gtba`).
-/

public section

namespace Papers.arxiv_2302_04087

open Filter Set Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Automata
open scoped Pointwise

/-! ### Observation 6.1(1): `𝓛_RPA ⊈ 𝓛_{Reg, PA}^ω` -/

/-- **Observation 6.1(1)** (`main.tex:772`): There exists an RPA-recognizable ω-language not
contained in `𝓛_{Reg, PA}^ω`, witnessed by `L = {a^n b^n | n ≥ 0} {a}^ω` over `Fin 2`. -/
theorem exists_rpa_not_lregpa :
    ∃ L : ωLanguage (Fin 2), IsLRPA L ∧ ¬ IsLRegPA L := by
  let L_anbn0 : Language (Fin 2) :=
    { w | ∃ n, w = List.replicate n 0 ++ List.replicate n 1 }
  let L : ωLanguage (Fin 2) := L_anbn0 * ({[0]} : Language (Fin 2))^ω
  have hmem_L : ∀ n, List.replicate n 0 ++ List.replicate n 1 ++ω ωSequence.const (0 : Fin 2) ∈ L :=
    fun n ↦ by
      dsimp only [L]
      rw [ωLanguage.hmul_def, ωLanguage.mem_def]
      exact ⟨_, ⟨n, rfl⟩, ωSequence.const 0, const_mem_omegaPow rfl, rfl⟩
  have hchar_L : ∀ w ∈ L,
      ∃ n, w = List.replicate n 0 ++ List.replicate n 1 ++ω ωSequence.const (0 : Fin 2) := by
    intro w hw
    dsimp only [L] at hw
    rw [ωLanguage.hmul_def, ωLanguage.mem_def] at hw
    rcases hw with ⟨u, ⟨n, rfl⟩, z, hz, hw_eq⟩
    dsimp only at hw_eq
    change z ∈ ({[0]} : Language (Fin 2))^ω at hz
    rw [ωLanguage.omegaPow_def, ωLanguage.mem_def] at hz
    rcases hz with ⟨vs, rfl, hvs⟩
    have hvs_eq : vs = ωSequence.const ([0] : List (Fin 2)) := by
      apply ωSequence.ext; intro m; exact (hvs m).1
    rw [hvs_eq, flatten_const_singleton] at hw_eq
    exact ⟨n, hw_eq.symm⟩
  -- Build a 3-state RPA recognizing `L`
  let e₀ : Fin 2 → ℕ := ![1, 0]
  let e₁ : Fin 2 → ℕ := ![0, 1]
  let t₀ : LabeledTransition (Fin 3) (Fin 2) 2 := ⟨0, 0, e₀, 0⟩
  let t₁ : LabeledTransition (Fin 3) (Fin 2) 2 := ⟨0, 1, e₁, 1⟩
  let t₂ : LabeledTransition (Fin 3) (Fin 2) 2 := ⟨1, 1, e₁, 1⟩
  let t₃ : LabeledTransition (Fin 3) (Fin 2) 2 := ⟨0, 0, 0, 2⟩
  let t₄ : LabeledTransition (Fin 3) (Fin 2) 2 := ⟨1, 0, 0, 2⟩
  let t₅ : LabeledTransition (Fin 3) (Fin 2) 2 := ⟨2, 0, 0, 2⟩
  let Δ : Set (LabeledTransition (Fin 3) (Fin 2) 2) := {t₀, t₁, t₂, t₃, t₄, t₅}
  let A : ParikhAutomaton (Fin 3) (Fin 2) 2 := {
    init := 0
    transitions := Δ
    finite_transitions :=
      (((((Set.finite_singleton t₅).insert t₄).insert t₃).insert t₂).insert t₁).insert t₀
    accept := {2}
    target := { v | v 0 = v 1 }
    semilinear_target := isSemilinearSet_diag_nat
  }
  have hbuild_a : ∀ n, ∃ trs, FinRunFrom Δ 0 0 (List.replicate n 0) trs ∧
      parikhImage trs 0 = n ∧ parikhImage trs 1 = 0 := by
    intro n; induction n with
    | zero => exact ⟨[], FinRunFrom.nil 0, rfl, rfl⟩
    | succ n ih =>
      rcases ih with ⟨trs, hrun, h0, h1⟩
      refine ⟨t₀ :: trs, FinRunFrom.cons (Or.inl rfl) hrun, ?_, ?_⟩
      · simp [parikhImage_cons, t₀, e₀, h0]; omega
      · simp [parikhImage_cons, t₀, e₀, h1]
  have hbuild_b1 : ∀ n, ∃ trs, FinRunFrom Δ 1 1 (List.replicate n 1) trs ∧
      parikhImage trs 0 = 0 ∧ parikhImage trs 1 = n := by
    intro n; induction n with
    | zero => exact ⟨[], FinRunFrom.nil 1, rfl, rfl⟩
    | succ n ih =>
      rcases ih with ⟨trs, hrun, h0, h1⟩
      refine ⟨t₂ :: trs, FinRunFrom.cons (Or.inr (Or.inr (Or.inl rfl))) hrun, ?_, ?_⟩
      · simp [parikhImage_cons, t₂, e₁, h0]
      · simp [parikhImage_cons, t₂, e₁, h1]; omega
  have hfrom2_step : ∀ {p : Fin 3} {a : Fin 2} {v : Fin 2 → ℕ} {q : Fin 3},
      ⟨p, a, v, q⟩ ∈ Δ → p = 2 → a = 0 ∧ v = 0 ∧ q = 2 := by
    intro p a v q hmem hp; subst hp
    simp only [Δ, Set.mem_insert_iff, Set.mem_singleton_iff,
      t₀, t₁, t₂, t₃, t₄, t₅, LabeledTransition.mk.injEq] at hmem
    rcases hmem with ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ |
      ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ | ⟨_, rfl, rfl, rfl⟩
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · exact ⟨rfl, rfl, rfl⟩
  have hfrom2_fin : ∀ {p q : Fin 3} {u : List (Fin 2)}
      {trs : List (LabeledTransition (Fin 3) (Fin 2) 2)},
      FinRunFrom Δ p q u trs → p = 2 →
      q = 2 ∧ u = List.replicate u.length 0 ∧ parikhImage trs 0 = 0 ∧ parikhImage trs 1 = 0 := by
    intro p q u trs h
    induction h with
    | nil _ => intro hp; exact ⟨hp, rfl, rfl, rfl⟩
    | @cons p' q' r' x v w₁ ts₁ hmem _ ih =>
      intro hp
      rcases hfrom2_step hmem hp with ⟨rfl, rfl, rfl⟩
      rcases ih rfl with ⟨rfl, hu, h0, h1⟩
      refine ⟨rfl, by simp [List.replicate_succ, ← hu], ?_, ?_⟩
      · simp [parikhImage_cons, h0]
      · simp [parikhImage_cons, h1]
  have hfrom1_fin : ∀ {p q : Fin 3} {u : List (Fin 2)}
      {trs : List (LabeledTransition (Fin 3) (Fin 2) 2)},
      FinRunFrom Δ p q u trs → p = 1 → q = 2 →
      ∃ m k, u = List.replicate m 1 ++ List.replicate (k + 1) 0 ∧
        parikhImage trs 0 = 0 ∧ parikhImage trs 1 = m := by
    intro p q u trs h
    induction h with
    | nil _ => intro hp hq; rw [hp] at hq; cases hq
    | @cons p' q' r' x v w₁ ts₁ hmem hrest ih =>
      intro hp hq; subst hp; subst hq
      simp only [Δ, Set.mem_insert_iff, Set.mem_singleton_iff,
        t₀, t₁, t₂, t₃, t₄, t₅, LabeledTransition.mk.injEq] at hmem
      rcases hmem with ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ | ⟨_, rfl, rfl, rfl⟩ |
        ⟨h, _, _, _⟩ | ⟨_, rfl, rfl, rfl⟩ | ⟨h, _, _, _⟩
      · cases h
      · cases h
      · rcases ih rfl rfl with ⟨m, k, rfl, h0, h1⟩
        refine ⟨m + 1, k, by simp [List.replicate_succ], ?_, ?_⟩
        · simp [parikhImage_cons, e₁, h0]
        · simp [parikhImage_cons, e₁, h1]; omega
      · cases h
      · rcases hfrom2_fin hrest rfl with ⟨_, hu, h0, h1⟩
        refine ⟨0, w₁.length, by simp [List.replicate_succ, ← hu], ?_, ?_⟩
        · simp [parikhImage_cons, h0]
        · simp [parikhImage_cons, h1]
      · cases h
  have hfrom0_fin : ∀ {p q : Fin 3} {u : List (Fin 2)}
      {trs : List (LabeledTransition (Fin 3) (Fin 2) 2)},
      FinRunFrom Δ p q u trs → p = 0 → q = 2 →
      ∃ n m k, u = List.replicate n 0 ++ List.replicate m 1 ++ List.replicate (k + 1) 0 ∧
        parikhImage trs 0 = n ∧ parikhImage trs 1 = m := by
    intro p q u trs h
    induction h with
    | nil _ => intro hp hq; rw [hp] at hq; cases hq
    | @cons p' q' r' x v w₁ ts₁ hmem hrest ih =>
      intro hp hq; subst hp; subst hq
      simp only [Δ, Set.mem_insert_iff, Set.mem_singleton_iff,
        t₀, t₁, t₂, t₃, t₄, t₅, LabeledTransition.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ | ⟨h, _, _, _⟩ |
        ⟨_, rfl, rfl, rfl⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩
      · rcases ih rfl rfl with ⟨n, m, k, rfl, h0, h1⟩
        refine ⟨n + 1, m, k, by simp [List.replicate_succ], ?_, ?_⟩
        · simp [parikhImage_cons, e₀, h0]; omega
        · simp [parikhImage_cons, e₀, h1]
      · rcases hfrom1_fin hrest rfl rfl with ⟨m, k, rfl, h0, h1⟩
        refine ⟨0, m + 1, k, by simp [List.replicate_succ], ?_, ?_⟩
        · simp [parikhImage_cons, e₁, h0]
        · simp [parikhImage_cons, e₁, h1]; omega
      · cases h
      · rcases hfrom2_fin hrest rfl with ⟨_, hu, h0, h1⟩
        refine ⟨0, 0, w₁.length, by simp [List.replicate_succ, ← hu], ?_, ?_⟩
        · simp [parikhImage_cons, h0]
        · simp [parikhImage_cons, h1]
      · cases h
      · cases h
  have hAlang : A.rpaLanguage = L := by
    apply ωLanguage.mem_ext; intro w
    rw [ParikhAutomaton.mem_rpaLanguage_iff]
    simp_rw [ParikhAutomaton.rpaAccepts_iff]
    constructor
    · rintro ⟨r, hrun, i, _, hiacc, hisum⟩
      have hi2 : runState r i = 2 := hiacc
      have hfin := hrun.extract_finRunFrom (Nat.zero_le i)
      rw [hrun.runState_zero, hi2] at hfin
      rcases hfrom0_fin hfin rfl rfl with ⟨n, m, k, hext, h0, h1⟩
      have hnm : n = m := by
        change parikhImage (r.extract 0 i) 0 = parikhImage (r.extract 0 i) 1 at hisum
        omega
      subst hnm
      have hpost : ∀ l, runState r (i + l) = 2 ∧ w (i + l) = 0 := by
        intro l; induction l with
        | zero =>
          rw [Nat.add_zero]
          have hs := hfrom2_step (hrun.mem i) hi2
          exact ⟨hi2, by rw [← hrun.sym i]; exact hs.1⟩
        | succ l ih =>
          have hs := hfrom2_step (hrun.mem (i + l)) ih.1
          have hst : runState r (i + (l + 1)) = 2 := by
            rw [← Nat.add_assoc, runState_apply, ← hrun.chain (i + l)]
            exact hs.2.2
          have hs' := hfrom2_step (hrun.mem (i + (l + 1))) hst
          exact ⟨hst, by rw [← hrun.sym _]; exact hs'.1⟩
      have hw_eq :
          w = List.replicate n 0 ++ List.replicate n 1 ++ω ωSequence.const (0 : Fin 2) := by
        rw [← ωSequence.append_extract_drop (n := i) (xs := w), hext, ωSequence_append_append]
        congr 1
        apply ωSequence.ext; intro j
        by_cases hj : j < k + 1
        · rw [ωSequence.get_append_left j _ _ (by simp; omega), List.getElem_replicate]
          rfl
        · rw [ωSequence.get_append_right' (xl := List.replicate (k + 1) 0)
            (xs := w.drop i) (by simp; omega), List.length_replicate, ωSequence.get_drop]
          exact (hpost (j - (k + 1))).2
      rw [hw_eq]
      exact hmem_L n
    · intro hw
      rcases hchar_L w hw with ⟨n, rfl⟩
      have hloop : OmegaRun Δ 2 (ωSequence.const 0) (ωSequence.const t₅) :=
        ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
      cases n with
      | zero =>
        let r : ωSequence (LabeledTransition (Fin 3) (Fin 2) 2) := t₃ ::ω ωSequence.const t₅
        have hrun : OmegaRun Δ 0 (ωSequence.const 0) r := by
          refine ⟨rfl, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
          · cases j <;> rfl
          · cases j <;> rfl
          · cases j with
            | zero => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            | succ _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        refine ⟨r, by simpa using hrun, 1, Nat.one_pos, rfl, ?_⟩
        have hex : r.extract 0 1 = [t₃] := by
          refine List.ext_getElem (by simp [length_extract]) fun j hj _ ↦ ?_
          have hj0 : j = 0 := by simp [length_extract] at hj; omega
          subst hj0; rw [get_extract (by omega)]; rfl
        rw [hex]; change parikhImage [t₃] 0 = parikhImage [t₃] 1; simp [t₃]
      | succ m =>
        rcases hbuild_a (m + 1) with ⟨trsA, hrunA, hA0, hA1⟩
        rcases hbuild_b1 m with ⟨trsB, hrunB, hB0, hB1⟩
        have hrunB' : FinRunFrom Δ 0 1 (List.replicate (m + 1) 1) (t₁ :: trsB) := by
          rw [List.replicate_succ]
          exact FinRunFrom.cons (Or.inr (Or.inl rfl)) hrunB
        have hrun_t4 : FinRunFrom Δ 1 2 [0] [t₄] :=
          FinRunFrom.cons (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (FinRunFrom.nil 2)
        let pre := trsA ++ (t₁ :: trsB) ++ [t₄]
        have hpre_run : FinRunFrom Δ 0 2
            ((List.replicate (m + 1) 0 ++ List.replicate (m + 1) 1) ++ [0]) pre :=
          (hrunA.append hrunB').append hrun_t4
        have hpre_len : pre.length = 2 * (m + 1) + 1 := by
          have := hpre_run.length_eq; simp at this; omega
        have hrun : OmegaRun Δ 0
            (List.replicate (m + 1) 0 ++ List.replicate (m + 1) 1 ++ω ωSequence.const 0)
            (pre ++ω ωSequence.const t₅) := by
          have hw_eq : ((List.replicate (m + 1) 0 ++ List.replicate (m + 1) 1) ++ [0]) ++ω
              ωSequence.const (0 : Fin 2) =
              List.replicate (m + 1) 0 ++ List.replicate (m + 1) 1 ++ω ωSequence.const 0 := by
            rw [ωSequence_append_append]
            congr 1; apply ωSequence.ext; intro j; cases j <;> rfl
          rw [← hw_eq]
          exact hpre_run.prepend_omegaRun hloop
        refine ⟨pre ++ω ωSequence.const t₅, hrun, pre.length, by omega, ?_, ?_⟩
        · change runState (pre ++ω ωSequence.const t₅) pre.length = 2
          rw [runState_apply, ωSequence.get_append_right' (xl := pre) (xs := ωSequence.const t₅)
            le_rfl]
          rfl
        · have hex : (pre ++ω ωSequence.const t₅).extract 0 pre.length = pre := by
            rw [extract_append_zero_right le_rfl, Nat.sub_self, extract_eq_nil, List.append_nil]
          rw [hex]
          change parikhImage pre 0 = parikhImage pre 1
          dsimp only [pre]
          rw [parikhImage_append, parikhImage_append, parikhImage_cons]
          change parikhImage trsA 0 + (t₁.vec 0 + parikhImage trsB 0) + parikhImage [t₄] 0 =
            parikhImage trsA 1 + (t₁.vec 1 + parikhImage trsB 1) + parikhImage [t₄] 1
          simp [t₁, t₄, e₁, hA0, hA1, hB0, hB1]; omega
  refine ⟨L, (isLRPA_iff L).mpr ⟨Fin 3, inferInstance, 2, A, hAlang⟩, ?_⟩
  refine not_isLRegPA_of_an_bn_tail (0 : Fin 2) 1 (ωSequence.const 0) L
    (fun n _ ↦ hmem_L n) (fun m n hmn hn hmem' ↦ ?_) (fun w hw _ hinf ↦ ?_)
  · rcases hchar_L _ hmem' with ⟨k, heq⟩
    have hget : ∀ j, (List.replicate m (0 : Fin 2) ++ List.replicate n 1 ++ω ωSequence.const 0) j =
        (List.replicate k 0 ++ List.replicate k 1 ++ω ωSequence.const 0) j :=
      fun j ↦ congrArg (fun s : ωSequence (Fin 2) ↦ s j) heq
    have hmk : m = k := by
      by_contra hne_mk
      rcases lt_or_gt_of_ne hne_mk with hlt | hgt
      · have h1 := hget m
        rw [ωSequence.get_append_left m _ _ (by simp; omega),
          List.getElem_append_right (by simp), List.getElem_replicate,
          ωSequence.get_append_left m _ _ (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_replicate] at h1
        exact absurd h1 (by decide)
      · have h1 := hget k
        rw [ωSequence.get_append_left k _ _ (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_replicate] at h1
        by_cases hk0 : k = 0
        · subst hk0
          rw [ωSequence.get_append_right' (xl := List.replicate 0 0 ++ List.replicate 0 1)
            (xs := ωSequence.const 0) (by simp)] at h1
          have h2 := hget m
          rw [ωSequence.get_append_left m _ _ (by simp; omega),
            List.getElem_append_right (by simp), List.getElem_replicate,
            ωSequence.get_append_right' (xl := List.replicate 0 0 ++ List.replicate 0 1)
              (xs := ωSequence.const 0) (by simp)] at h2
          simp [ωSequence.const] at h2
        · rw [ωSequence.get_append_left k _ _ (by simp; omega),
            List.getElem_append_right (by simp), List.getElem_replicate] at h1
          exact absurd h1 (by decide)
    subst hmk
    rcases lt_or_gt_of_ne hmn.symm with hlt | hgt
    · have h1 := hget (m + n)
      rw [ωSequence.get_append_right' (xl := List.replicate m 0 ++ List.replicate n 1)
          (xs := ωSequence.const 0) (by simp),
        ωSequence.get_append_left (m + n) _ _ (by simp; omega),
        List.getElem_append_right (by simp), List.getElem_replicate] at h1
      simp [ωSequence.const] at h1
    · have h1 := hget (m + m)
      rw [ωSequence.get_append_left (m + m) _ _ (by simp; omega),
        List.getElem_append_right (by simp), List.getElem_replicate,
        ωSequence.get_append_right' (xl := List.replicate m 0 ++ List.replicate m 1)
          (xs := ωSequence.const 0) (by simp)] at h1
      simp [ωSequence.const] at h1
  · rcases hchar_L w hw with ⟨k, rfl⟩
    rw [Filter.frequently_atTop] at hinf
    rcases hinf (2 * k) with ⟨j, hj, hjb⟩
    rw [ωSequence.get_append_right' (xl := List.replicate k 0 ++ List.replicate k 1)
      (xs := ωSequence.const 0) (by simp; omega)] at hjb
    simp [ωSequence.const] at hjb

/-! ### Observation 6.1(2): `𝓛_{Reg, PA}^ω ⊊ 𝓛_{PA, PA}^ω` -/

/-- **Observation 6.1(2), inclusion** (`main.tex:773`): `𝓛_{Reg, PA}^ω ⊆ 𝓛_{PA, PA}^ω`. -/
theorem isLPAPA_of_isLRegPA {α : Type*} [Finite α] [Inhabited α] {L : ωLanguage α}
    (hL : IsLRegPA L) : IsLPAPA L := by
  rw [isLRegPA_iff, isBuchiForm_iff] at hL
  rw [isLPAPA_iff, isBuchiForm_iff]
  rcases hL with ⟨n, U, V, hUV, rfl⟩
  exact ⟨n, U, V, fun i ↦ ⟨isParikhRecognizable_of_isRegular (hUV i).1, (hUV i).2⟩, rfl⟩

/-- **Observation 6.1(2), strictness** (`main.tex:773`): There exists an ω-language in
`𝓛_{PA, PA}^ω` not contained in `𝓛_{Reg, PA}^ω`, witnessed by
`L = {a^n b^n | n ≥ 1} {c^n d^n | n ≥ 1}^ω` over `Fin 4`. -/
theorem exists_lpapa_not_lregpa :
    ∃ L : ωLanguage (Fin 4), IsLPAPA L ∧ ¬ IsLRegPA L := by
  let U : Language (Fin 4) :=
    { w | ∃ n, 1 ≤ n ∧ w = List.replicate n 0 ++ List.replicate n 1 }
  let V : Language (Fin 4) :=
    { w | ∃ n, 1 ≤ n ∧ w = List.replicate n 2 ++ List.replicate n 3 }
  let L : ωLanguage (Fin 4) := U * V^ω
  have hL_papa : IsLPAPA L := by
    rw [isLPAPA_iff, isBuchiForm_iff]
    refine ⟨1, fun _ ↦ U, fun _ ↦ V,
      fun _ ↦ ⟨isParikhRecognizable_an_bn 0 1 1, isParikhRecognizable_an_bn 2 3 1⟩, ?_⟩
    apply ωLanguage.mem_ext; intro w
    rw [ωLanguage.mem_iSup]
    exact ⟨fun hw ↦ ⟨0, hw⟩, fun ⟨_, hw⟩ ↦ hw⟩
  let tail : ωSequence (Fin 4) := (ωSequence.const ([2, 3] : List (Fin 4))).flatten
  have htail_mem : tail ∈ V^ω := by
    rw [ωLanguage.omegaPow_def, ωLanguage.mem_def]
    exact ⟨ωSequence.const [2, 3], rfl, fun _ ↦ ⟨⟨1, le_rfl, rfl⟩, List.cons_ne_nil _ _⟩⟩
  have hV_only23 : ∀ z ∈ V^ω, ∀ j, z j = 2 ∨ z j = 3 := by
    intro z hz j
    rw [ωLanguage.omegaPow_def, ωLanguage.mem_def] at hz
    rcases hz with ⟨vs, rfl, hvs⟩
    have hpos : ∀ m, 0 < (vs m).length := fun m ↦ List.length_pos_of_ne_nil (hvs m).2
    have hmono : StrictMono vs.cumLen :=
      strictMono_nat_of_lt_succ fun m ↦ by simp [ωSequence.cumLen_succ, hpos m]
    let m := Nat.segment (fun r ↦ vs.cumLen r) j
    have hlo : vs.cumLen m ≤ j := Nat.segment_lower_bound hmono rfl j
    have hhi : j < vs.cumLen (m + 1) := Nat.segment_upper_bound hmono rfl j
    have hsub : j - vs.cumLen m < (vs m).length := by rw [ωSequence.cumLen_succ] at hhi; omega
    have hget := ωSequence.flatten_get_add vs hsub hpos
    rw [show vs.cumLen m + (j - vs.cumLen m) = j by omega] at hget
    rw [hget]
    rcases (hvs m).1 with ⟨k, _, hvk⟩
    have hmem : (vs m)[j - vs.cumLen m] ∈ List.replicate k 2 ++ List.replicate k 3 :=
      hvk ▸ List.getElem_mem hsub
    simp only [List.mem_append, List.mem_replicate] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  refine ⟨L, hL_papa, ?_⟩
  refine not_isLRegPA_of_an_bn_tail (0 : Fin 4) 1 tail L
    (fun n hn ↦ by
      dsimp only [L]
      rw [ωLanguage.hmul_def, ωLanguage.mem_def]
      exact ⟨_, ⟨n, hn, rfl⟩, tail, htail_mem, rfl⟩)
    (fun m n hmn hn hmem' ↦ ?_) (fun w hw _ hinf ↦ ?_)
  · dsimp only [L] at hmem'
    rw [ωLanguage.hmul_def, ωLanguage.mem_def] at hmem'
    rcases hmem' with ⟨u, ⟨k, hk, rfl⟩, z, hz, heq⟩
    dsimp only at heq
    have hget : ∀ j, (List.replicate m (0 : Fin 4) ++ List.replicate n 1 ++ω tail) j =
        (List.replicate k 0 ++ List.replicate k 1 ++ω z) j :=
      fun j ↦ congrArg (fun s : ωSequence (Fin 4) ↦ s j) heq.symm
    have hmk : m = k := by
      by_contra hne_mk
      rcases lt_or_gt_of_ne hne_mk with hlt | hgt
      · have h1 := hget m
        rw [ωSequence.get_append_left m _ _ (by simp; omega),
          List.getElem_append_right (by simp), List.getElem_replicate,
          ωSequence.get_append_left m _ _ (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_replicate] at h1
        exact absurd h1 (by decide)
      · have h1 := hget k
        rw [ωSequence.get_append_left k _ _ (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_replicate,
          ωSequence.get_append_left k _ _ (by simp; omega),
          List.getElem_append_right (by simp), List.getElem_replicate] at h1
        exact absurd h1 (by decide)
    subst hmk
    rcases lt_or_gt_of_ne hmn.symm with hlt | hgt
    · have h1 := hget (m + n)
      rw [ωSequence.get_append_right' (xl := List.replicate m 0 ++ List.replicate n 1)
          (xs := tail) (by simp),
        ωSequence.get_append_left (m + n) _ _ (by simp; omega),
        List.getElem_append_right (by simp), List.getElem_replicate] at h1
      rcases hV_only23 tail htail_mem _ with h | h <;> rw [h] at h1 <;> cases h1
    · have h1 := hget (m + m)
      rw [ωSequence.get_append_left (m + m) _ _ (by simp; omega),
        List.getElem_append_right (by simp), List.getElem_replicate,
        ωSequence.get_append_right' (xl := List.replicate m 0 ++ List.replicate m 1)
          (xs := z) (by simp)] at h1
      rcases hV_only23 z hz _ with h | h <;> rw [h] at h1 <;> cases h1
  · dsimp only [L] at hw
    rw [ωLanguage.hmul_def, ωLanguage.mem_def] at hw
    rcases hw with ⟨u, ⟨k, _, rfl⟩, z, hz, heq⟩
    dsimp only at heq
    subst heq
    rw [Filter.frequently_atTop] at hinf
    rcases hinf (2 * k) with ⟨j, hj, hjb⟩
    rw [ωSequence.get_append_right' (xl := List.replicate k 0 ++ List.replicate k 1)
      (xs := z) (by simp; omega)] at hjb
    rcases hV_only23 z hz _ with h | h <;> rw [h] at hjb <;> cases hjb

/-! ### Observation 6.1(3): `𝓛_{Reg, Reg}^ω ⊆ 𝓛_{Reg, PA}^ω` and `{a^n b^n | n ≥ 1}^ω ∉ 𝓛_PPBA` -/

/-- **Observation 6.1(3), inclusion** (`main.tex:774`): `𝓛_{Reg, Reg}^ω ⊆ 𝓛_{Reg, PA}^ω`. -/
theorem isLRegPA_of_isLRegReg {α : Type*} [Finite α] [Inhabited α] {L : ωLanguage α}
    (hL : IsLRegReg L) : IsLRegPA L := by
  rw [isLRegReg_iff, isBuchiForm_iff] at hL
  rw [isLRegPA_iff, isBuchiForm_iff]
  rcases hL with ⟨n, U, V, hUV, rfl⟩
  exact ⟨n, U, V, fun i ↦ ⟨(hUV i).1, isParikhRecognizable_of_isRegular (hUV i).2⟩, rfl⟩

/-- Every ω-power of a Parikh-recognizable language belongs to `𝓛_{Reg, PA}^ω` (`main.tex:774`). -/
theorem isLRegPA_omegaPow_of_isParikhRecognizable {α : Type*} [Inhabited α] {V : Language α}
    (hV : IsParikhRecognizable V) : IsLRegPA (V^ω) := by
  rw [isLRegPA_iff, isBuchiForm_iff]
  refine ⟨1, fun _ ↦ 1, fun _ ↦ V, fun _ ↦ ⟨Language.IsRegular.one, hV⟩, ?_⟩
  apply ωLanguage.mem_ext; intro w
  rw [ωLanguage.mem_iSup]
  simp only [ωLanguage.one_hmul]
  exact ⟨fun hw ↦ ⟨0, hw⟩, fun ⟨_, hw⟩ ↦ hw⟩

/-- Helper: finite-length lists over a finite set of elements form a finite set. -/
private theorem finite_lists_len_le {β : Type*} {S : Set β} (hS : S.Finite) (N : ℕ) :
    ({ l : List β | l.length ≤ N ∧ ∀ x ∈ l, x ∈ S }).Finite := by
  have hlen_eq : ∀ k : ℕ, ({ l : List β | l.length = k ∧ ∀ x ∈ l, x ∈ S }).Finite := by
    intro k; induction k with
    | zero =>
      refine (Set.finite_singleton ([] : List β)).subset ?_
      rintro l ⟨hl, _⟩
      exact List.eq_nil_of_length_eq_zero hl
    | succ k ih =>
      refine ((hS.prod ih).image fun p : β × List β ↦ p.1 :: p.2).subset ?_
      rintro l ⟨hl, hmem⟩
      cases l with
      | nil => simp at hl
      | cons x xs =>
        refine ⟨(x, xs), ⟨hmem x List.mem_cons_self, by simpa using hl,
          fun y hy ↦ hmem y (List.mem_cons_of_mem _ hy)⟩, rfl⟩
  refine ((Set.finite_Iic N).biUnion fun k _ ↦ hlen_eq k).subset ?_
  rintro l ⟨hle, hmem⟩
  exact Set.mem_biUnion hle ⟨rfl, hmem⟩

/-- **Observation 6.1(3), separation** (`main.tex:774`): The ω-language
`L = {a^n b^n | n ≥ 1}^ω` over `Fin 2` belongs to `𝓛_{Reg, PA}^ω`, yet is neither
PPBA-recognizable nor ω-regular. -/
theorem exists_lregpa_not_ppba_not_omegaRegular :
    ∃ L : ωLanguage (Fin 2), IsLRegPA L ∧ ¬ IsLPPBA L ∧ ¬ L.IsRegular := by
  let V : Language (Fin 2) :=
    { w | ∃ n, 1 ≤ n ∧ w = List.replicate n 0 ++ List.replicate n 1 }
  let L : ωLanguage (Fin 2) := V^ω
  have hL_regpa : IsLRegPA L :=
    isLRegPA_omegaPow_of_isParikhRecognizable (isParikhRecognizable_an_bn (0 : Fin 2) 1 1)
  have hnot_ppba : ¬ IsLPPBA L := by
    intro hppba
    rw [isLPPBA_iff] at hppba
    rcases hppba with ⟨Q, hQfin, d, A, hAlang⟩
    have : Fintype Q := Fintype.ofFinite Q
    let N : ℕ := Nat.card Q + 2
    have hN2 : 2 ≤ N := by omega
    let block : List (Fin 2) := List.replicate N 0 ++ List.replicate N 1
    have hblock_len : block.length = 2 * N := by simp [block]; omega
    have hblock_pos : 0 < block.length := by omega
    let bseq : ωSequence (List (Fin 2)) := ωSequence.const block
    let w : ωSequence (Fin 2) := bseq.flatten
    have hcum_b : ∀ m, bseq.cumLen m = 2 * N * m := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => simp [ωSequence.cumLen_succ, ih, bseq, hblock_len]; ring
    have hw_get : ∀ m j, j < 2 * N → w (2 * N * m + j) = if j < N then 0 else 1 := by
      intro m j hj
      have hpos : ∀ r, 0 < (bseq r).length := fun _ ↦ hblock_pos
      have hget := ωSequence.flatten_get_add bseq (n := m) (k := j)
        (by simp [bseq, hblock_len]; omega) hpos
      rw [hcum_b m] at hget
      rw [hget]
      change block[j]'(by omega) = _
      by_cases hjn : j < N
      · simp only [hjn, ↓reduceIte, block]
        rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      · simp only [hjn, ↓reduceIte, block]
        rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
    have hw_mem : w ∈ L := by
      dsimp only [L]
      rw [ωLanguage.omegaPow_def, ωLanguage.mem_def]
      exact ⟨bseq, rfl, fun _ ↦ ⟨⟨N, by omega, rfl⟩, List.ne_nil_of_length_pos hblock_pos⟩⟩
    rw [← hAlang, ParikhAutomaton.mem_ppbaLanguage_iff] at hw_mem
    rcases hw_mem with ⟨r, hrun, hr_acc⟩
    rw [ParikhAutomaton.ppbaAccepts_iff] at hr_acc
    -- In every block `m`, pigeonhole gives a cycle inside the `a^N` prefix
    have hcyc : ∀ m : ℕ, ∃ p q, p < q ∧ q ≤ Nat.card Q ∧
        runState r (2 * N * m + p) = runState r (2 * N * m + q) := by
      intro m
      let f : Fin (Nat.card Q + 1) → Q := fun j ↦ runState r (2 * N * m + j.val)
      have hlt : Fintype.card Q < Fintype.card (Fin (Nat.card Q + 1)) := by
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; omega
      rcases Fintype.exists_ne_map_eq_of_card_lt f hlt with ⟨p, q, hpq, hfeq⟩
      have hne : p.val ≠ q.val := fun h ↦ hpq (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · exact ⟨p.val, q.val, hlt', by omega, hfeq⟩
      · exact ⟨q.val, p.val, hgt', by omega, hfeq.symm⟩
    let p : ℕ → ℕ := fun m ↦ Classical.choose (hcyc m)
    let q : ℕ → ℕ := fun m ↦ Classical.choose (Classical.choose_spec (hcyc m))
    have hpq_lt : ∀ m, p m < q m :=
      fun m ↦ (Classical.choose_spec (Classical.choose_spec (hcyc m))).1
    have hq_le : ∀ m, q m ≤ Nat.card Q :=
      fun m ↦ (Classical.choose_spec (Classical.choose_spec (hcyc m))).2.1
    have hst_eq : ∀ m, runState r (2 * N * m + p m) = runState r (2 * N * m + q m) :=
      fun m ↦ (Classical.choose_spec (Classical.choose_spec (hcyc m))).2.2
    -- Each extracted cycle `σ m` lies in a finite set of transition lists of length `≤ N`
    let σ : ℕ → List (LabeledTransition Q (Fin 2) d) :=
      fun m ↦ r.extract (2 * N * m + p m) (2 * N * m + q m)
    let S : Set (List (LabeledTransition Q (Fin 2) d)) :=
      { l | l.length ≤ N ∧ ∀ t ∈ l, t ∈ A.transitions }
    have hSfin : S.Finite := finite_lists_len_le A.finite_transitions N
    have hσ_mem : ∀ m, σ m ∈ S := fun m ↦ by
      refine ⟨by simp [σ, length_extract]; have := hq_le m; omega, fun t ht ↦ ?_⟩
      rw [List.mem_iff_getElem] at ht
      rcases ht with ⟨j, hj, rfl⟩
      rw [get_extract (by simpa [σ, length_extract] using hj)]
      exact hrun.mem _
    have : Finite S := hSfin.to_subtype
    have : Fintype S := Fintype.ofFinite S
    let g : Fin (Fintype.card S + 1) → S := fun m ↦ ⟨σ m.val, hσ_mem m.val⟩
    rcases Fintype.exists_ne_map_eq_of_card_lt g (by rw [Fintype.card_fin]; omega) with
      ⟨m₁', m₂', hmne', hgeq⟩
    have hmne : m₁'.val ≠ m₂'.val := fun h ↦ hmne' (Fin.ext h)
    have hσ_pair : ∃ m₁ m₂, m₁ < m₂ ∧ σ m₁ = σ m₂ := by
      rcases lt_or_gt_of_ne hmne with hlt | hgt
      · exact ⟨m₁'.val, m₂'.val, hlt, congrArg Subtype.val hgeq⟩
      · exact ⟨m₂'.val, m₁'.val, hgt, (congrArg Subtype.val hgeq).symm⟩
    rcases hσ_pair with ⟨m₁, m₂, hm₁₂, hσ_eq⟩
    let a₁ := 2 * N * m₁ + p m₁
    let b₁ := 2 * N * m₁ + q m₁
    let a₂ := 2 * N * m₂ + p m₂
    let b₂ := 2 * N * m₂ + q m₂
    let ℓ := b₁ - a₁
    have hℓ_pos : 1 ≤ ℓ := by have := hpq_lt m₁; omega
    have hℓ_le : ℓ ≤ N - 2 := by have := hq_le m₁; omega
    have hℓ_eq2 : b₂ - a₂ = ℓ := by
      have hlen := congrArg List.length hσ_eq
      simp only [σ, length_extract] at hlen
      omega
    have hb₁_lt_blk : b₁ < 2 * N * m₁ + N := by have := hq_le m₁; omega
    have hblk_le : 2 * N * m₁ + 2 * N ≤ 2 * N * m₂ := by nlinarith
    have hb₁_lt_a₂ : b₁ < a₂ := by omega
    have ha₁_lt_a₂sub : a₁ < a₂ - ℓ := by omega
    have ha₂_sub_add : a₂ - ℓ + ℓ = a₂ := by omega
    have hst₁ : runState r a₁ = runState r b₁ := hst_eq m₁
    have hst₂ : runState r a₂ = runState r b₂ := hst_eq m₂
    -- Index splicing map `φ`: delete `[a₁, b₁)` and insert a copy of `[a₂, b₂)` before `a₂`
    let φ : ℕ → ℕ := fun i ↦
      if i < a₁ then i
      else if i < a₂ - ℓ then i + ℓ
      else if i < a₂ then a₂ + (i - (a₂ - ℓ))
      else i
    let r' : ωSequence (LabeledTransition Q (Fin 2) d) := ⟨fun i ↦ r (φ i)⟩
    let w' : ωSequence (Fin 2) := ⟨fun i ↦ w (φ i)⟩
    have hrun' : OmegaRun A.transitions A.init w' r' := by
      refine ⟨?_, fun i ↦ ?_, fun i ↦ hrun.sym (φ i), fun i ↦ hrun.mem (φ i)⟩
      · change (r (φ 0)).src = A.init
        by_cases h0 : 0 < a₁
        · simp only [φ, h0, ↓reduceIte]; exact hrun.init
        · have ha₁0 : a₁ = 0 := by omega
          have h0' : 0 < a₂ - ℓ := by omega
          simp only [φ, h0, h0', ↓reduceIte, Nat.zero_add]
          have hℓb₁ : ℓ = b₁ := by omega
          rw [hℓb₁, ← runState_apply, ← hst₁, ha₁0, hrun.runState_zero]
      · change (r (φ i)).dst = (r (φ (i + 1))).src
        by_cases h1 : i + 1 < a₁
        · have h1' : i < a₁ := by omega
          simp only [φ, h1, h1', ↓reduceIte]
          exact hrun.chain i
        · by_cases h2 : i < a₁
          · -- Seam 1 → 2: `i + 1 = a₁`
            have h2' : i + 1 < a₂ - ℓ := by omega
            simp only [φ, h1, h2, h2', ↓reduceIte]
            have hdst : (r i).dst = runState r a₁ := by
              rw [hrun.chain i, show i + 1 = a₁ by omega]; rfl
            rw [hdst, hst₁, show i + 1 + ℓ = b₁ by omega]; rfl
          · by_cases h3 : i + 1 < a₂ - ℓ
            · have h3' : i < a₂ - ℓ := by omega
              simp only [φ, h1, h2, h3, h3', ↓reduceIte]
              simpa [Nat.add_assoc, Nat.add_comm 1 ℓ] using hrun.chain (i + ℓ)
            · by_cases h4 : i < a₂ - ℓ
              · -- Seam 2 → 3: `i + 1 = a₂ - ℓ`
                have h4' : i + 1 < a₂ := by omega
                simp only [φ, h1, h2, h3, h4, h4', ↓reduceIte]
                have hiℓ : i + ℓ + 1 = a₂ := by omega
                have hsub0 : i + 1 - (a₂ - ℓ) = 0 := by omega
                rw [hsub0, Nat.add_zero, ← hiℓ]
                exact hrun.chain (i + ℓ)
              · by_cases h5 : i + 1 < a₂
                · have h5' : i < a₂ := by omega
                  simp only [φ, h1, h2, h3, h4, h5, h5', ↓reduceIte]
                  have hstep : a₂ + (i + 1 - (a₂ - ℓ)) = a₂ + (i - (a₂ - ℓ)) + 1 := by omega
                  rw [hstep]
                  exact hrun.chain _
                · by_cases h6 : i < a₂
                  · -- Seam 3 → 4: `i + 1 = a₂`
                    simp only [φ, h1, h2, h3, h4, h5, h6, ↓reduceIte]
                    have hpos : a₂ + (i - (a₂ - ℓ)) + 1 = b₂ := by omega
                    have hdst : (r (a₂ + (i - (a₂ - ℓ)))).dst = runState r b₂ := by
                      rw [hrun.chain _, hpos]; rfl
                    rw [hdst, ← hst₂, show i + 1 = a₂ by omega]; rfl
                  · simp only [φ, h1, h2, h3, h4, h5, h6, ↓reduceIte]
                    exact hrun.chain i
    -- For every `i ≥ a₂`, `parikhImage (r'.extract 0 i) = parikhImage (r.extract 0 i)`
    have hpi_eq : ∀ i, a₂ ≤ i → parikhImage (r'.extract 0 i) = parikhImage (r.extract 0 i) := by
      intro i hi
      have h1 : r'.extract 0 a₁ = r.extract 0 a₁ := by
        refine List.ext_getElem (by simp [length_extract]) fun j hj _ ↦ ?_
        have hlt : j < a₁ := by simpa [length_extract] using hj
        rw [get_extract hlt, get_extract hlt, Nat.zero_add]
        change r (φ j) = r j
        simp only [φ, hlt, ↓reduceIte]
      have h2 : r'.extract a₁ (a₂ - ℓ) = r.extract b₁ a₂ := by
        refine List.ext_getElem (by simp [length_extract]; omega) fun j hj _ ↦ ?_
        have hlt : j < a₂ - ℓ - a₁ := by simpa [length_extract] using hj
        rw [get_extract hlt, get_extract (by omega)]
        change r (φ (a₁ + j)) = r (b₁ + j)
        simp only [φ, show ¬ a₁ + j < a₁ by omega, show a₁ + j < a₂ - ℓ by omega, ↓reduceIte]
        congr 1; omega
      have h3 : r'.extract (a₂ - ℓ) a₂ = r.extract a₂ b₂ := by
        refine List.ext_getElem (by simp [length_extract]; omega) fun j hj _ ↦ ?_
        have hlt : j < a₂ - (a₂ - ℓ) := by simpa [length_extract] using hj
        rw [get_extract hlt, get_extract (by omega)]
        change r (φ (a₂ - ℓ + j)) = r (a₂ + j)
        simp only [φ, show ¬ a₂ - ℓ + j < a₁ by omega, show ¬ a₂ - ℓ + j < a₂ - ℓ by omega,
          show a₂ - ℓ + j < a₂ by omega, ↓reduceIte]
        congr 1; omega
      have h4 : r'.extract a₂ i = r.extract a₂ i := by
        refine List.ext_getElem (by simp [length_extract]) fun j hj _ ↦ ?_
        have hlt : j < i - a₂ := by simpa [length_extract] using hj
        rw [get_extract hlt, get_extract hlt]
        change r (φ (a₂ + j)) = r (a₂ + j)
        simp only [φ, show ¬ a₂ + j < a₁ by omega, show ¬ a₂ + j < a₂ - ℓ by omega,
          show ¬ a₂ + j < a₂ by omega, ↓reduceIte]
      have hsplit' : r'.extract 0 i =
          (r'.extract 0 a₁ ++ r'.extract a₁ (a₂ - ℓ)) ++
          (r'.extract (a₂ - ℓ) a₂ ++ r'.extract a₂ i) := by
        rw [append_extract_extract (Nat.zero_le a₁) (le_of_lt ha₁_lt_a₂sub),
          append_extract_extract (by omega) hi,
          append_extract_extract (Nat.zero_le (a₂ - ℓ)) (by omega)]
      have hsplit : r.extract 0 i =
          (r.extract 0 a₁ ++ r.extract a₁ b₁) ++
          (r.extract b₁ a₂ ++ r.extract a₂ i) := by
        rw [append_extract_extract (Nat.zero_le a₁) (by omega),
          append_extract_extract (le_of_lt hb₁_lt_a₂) hi,
          append_extract_extract (Nat.zero_le b₁) (by omega)]
      have hσ_eq' : r.extract a₁ b₁ = r.extract a₂ b₂ := hσ_eq
      rw [hsplit', hsplit, h1, h2, h3, h4, ← hσ_eq']
      simp only [parikhImage_append]
      ext c; simp only [Pi.add_apply]; ring
    have hw'_mem : w' ∈ L := by
      rw [← hAlang, ParikhAutomaton.mem_ppbaLanguage_iff]
      refine ⟨r', hrun', (ParikhAutomaton.ppbaAccepts_iff A r').mpr ?_⟩
      rw [Filter.frequently_atTop] at hr_acc ⊢
      intro M
      rcases hr_acc (max M a₂) with ⟨i, hi, hipos, hiacc, hipi⟩
      have hia₂ : a₂ ≤ i := le_trans (le_max_right M a₂) hi
      refine ⟨i, le_trans (le_max_left M a₂) hi, hipos, ?_, ?_⟩
      · have hst' : runState r' i = runState r i := by
          change (r (φ i)).src = (r i).src
          simp only [φ, show ¬ i < a₁ by omega, show ¬ i < a₂ - ℓ by omega,
            show ¬ i < a₂ by omega, ↓reduceIte]
        rwa [hst']
      · rwa [hpi_eq i hia₂]
    -- Show `w' ∉ V^ω` by stripping the first `m₁` intact blocks `0^N 1^N`
    have hV_head : ∀ z ∈ V^ω, ∃ n ≥ 1,
        z.extract 0 (2 * n) = List.replicate n 0 ++ List.replicate n 1 ∧ z.drop (2 * n) ∈ V^ω := by
      intro z hz
      rw [ωLanguage.omegaPow_def, ωLanguage.mem_def] at hz
      rcases hz with ⟨vs, rfl, hvs⟩
      have hpos : ∀ m, 0 < (vs m).length := fun m ↦ List.length_pos_of_ne_nil (hvs m).2
      have hsplit : vs.flatten = vs 0 ++ω (vs.tail).flatten := by
        have hvs_eq : vs = vs 0 ::ω vs.tail := (ωSequence.cons_head_tail vs).symm
        conv_lhs => rw [hvs_eq]
        exact (ωSequence.cons_flatten (by intro m; cases m <;> [exact hpos 0; exact hpos _])).symm
      rcases (hvs 0).1 with ⟨n, hn, hv0⟩
      have hlen : (vs 0).length = 2 * n := by rw [hv0]; simp; omega
      refine ⟨n, hn, ?_, ?_⟩
      · rw [hsplit, ← hlen, extract_append_zero_right le_rfl, Nat.sub_self, extract_eq_nil,
          List.append_nil, hv0]
      · have hdrop : (vs 0 ++ω (vs.tail).flatten).drop (2 * n) = (vs.tail).flatten := by
          rw [← hlen]; exact ωSequence.drop_append_ωSequence _ _
        rw [hsplit, hdrop]
        exact ⟨vs.tail, rfl, fun m ↦ hvs (m + 1)⟩
    have hget_anbn : ∀ {z : ωSequence (Fin 2)} {n j : ℕ},
        z.extract 0 (2 * n) = List.replicate n 0 ++ List.replicate n 1 → j < 2 * n →
        z j = if j < n then 0 else 1 := by
      intro z n j hext hj
      have h1 : (z.extract 0 (2 * n))[j]'(by rw [length_extract]; omega) =
          (List.replicate n (0 : Fin 2) ++ List.replicate n 1)[j]'(by simp; omega) := by
        simp [hext]
      rw [get_extract hj, Nat.zero_add] at h1
      split_ifs with hjn
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at h1; exact h1
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate] at h1; exact h1
    have hV_strip : ∀ k (z : ωSequence (Fin 2)), z ∈ V^ω →
        (∀ m < k, ∀ j < 2 * N, z (2 * N * m + j) = if j < N then 0 else 1) →
        z.drop (2 * N * k) ∈ V^ω := by
      intro k; induction k with
      | zero => intro z hz _; simpa using hz
      | succ k ih =>
        intro z hz hpref
        rcases hV_head z hz with ⟨n, hn, hext, hdrop⟩
        have hnN : n = N := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 := hget_anbn hext (show n < 2 * n by omega)
            simp only [lt_irrefl, ↓reduceIte] at h1
            have h2 := hpref 0 (Nat.succ_pos k) n (by omega)
            simp only [Nat.mul_zero, Nat.zero_add, hlt, ↓reduceIte] at h2
            rw [h1] at h2; cases h2
          · have h1 := hget_anbn hext (show N < 2 * n by omega)
            simp only [hgt, ↓reduceIte] at h1
            have h2 := hpref 0 (Nat.succ_pos k) N (by omega)
            simp only [Nat.mul_zero, Nat.zero_add, lt_irrefl, ↓reduceIte] at h2
            rw [h1] at h2; cases h2
        subst hnN
        have hpref' : ∀ m < k, ∀ j < 2 * N,
            (z.drop (2 * N)) (2 * N * m + j) = if j < N then 0 else 1 := by
          intro m hm j hj
          rw [ωSequence.get_drop, show 2 * N + (2 * N * m + j) = 2 * N * (m + 1) + j by ring]
          exact hpref (m + 1) (Nat.succ_lt_succ hm) j hj
        have hd := ih (z.drop (2 * N)) hdrop hpref'
        rw [ωSequence.drop_drop, show 2 * N + 2 * N * k = 2 * N * (k + 1) by ring] at hd
        exact hd
    have hdrop_m1 : w'.drop (2 * N * m₁) ∈ V^ω := by
      refine hV_strip m₁ w' hw'_mem fun m hm j hj ↦ ?_
      have hidx : 2 * N * m + j < a₁ := by
        have : 2 * N * m + 2 * N ≤ 2 * N * m₁ := by nlinarith
        omega
      change w (φ (2 * N * m + j)) = _
      simp only [φ, hidx, ↓reduceIte]
      exact hw_get m j hj
    let z := w'.drop (2 * N * m₁)
    have hz_get : ∀ j < 2 * N - ℓ, z j = if j < N - ℓ then 0 else 1 := by
      intro j hj
      dsimp only [z]
      rw [ωSequence.get_drop]
      change w (φ (2 * N * m₁ + j)) = _
      by_cases hjp : j < p m₁
      · have h1 : 2 * N * m₁ + j < a₁ := by omega
        simp only [φ, h1, ↓reduceIte]
        rw [hw_get m₁ j (by omega)]
        have hq := hq_le m₁
        simp [show j < N by omega, show j < N - ℓ by omega]
      · have h1 : ¬ 2 * N * m₁ + j < a₁ := by omega
        have h2 : 2 * N * m₁ + j < a₂ - ℓ := by omega
        simp only [φ, h1, h2, ↓reduceIte]
        rw [Nat.add_assoc, hw_get m₁ (j + ℓ) (by omega)]
        by_cases hjn : j < N - ℓ
        · simp [hjn, show j + ℓ < N by omega]
        · simp [hjn, show ¬ j + ℓ < N by omega]
    rcases hV_head z hdrop_m1 with ⟨n, hn, hext, hdrop_z⟩
    have hn_eq : n = N - ℓ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hget_anbn hext (show n < 2 * n by omega)
        simp only [lt_irrefl, ↓reduceIte] at h1
        have h2 := hz_get n (by omega)
        simp only [hlt, ↓reduceIte] at h2
        rw [h1] at h2; cases h2
      · have h1 := hget_anbn hext (show N - ℓ < 2 * n by omega)
        simp only [hgt, ↓reduceIte] at h1
        have h2 := hz_get (N - ℓ) (by omega)
        simp only [lt_irrefl, ↓reduceIte] at h2
        rw [h1] at h2; cases h2
    subst hn_eq
    rcases hV_head (z.drop (2 * (N - ℓ))) hdrop_z with ⟨n', hn', hext', _⟩
    have h0 := hget_anbn hext' (show 0 < 2 * n' by omega)
    simp only [show 0 < n' by omega, ↓reduceIte] at h0
    rw [ωSequence.get_drop, Nat.add_zero] at h0
    have h1 := hz_get (2 * (N - ℓ)) (by omega)
    simp only [show ¬ 2 * (N - ℓ) < N - ℓ by omega, ↓reduceIte] at h1
    rw [h0] at h1; cases h1
  refine ⟨L, hL_regpa, hnot_ppba, fun hreg ↦ hnot_ppba ?_⟩
  exact isLPPBA_of_isLRPBA (isLRPBA_of_isOmegaRegular hreg)

/-! ### Figure 2 Overview Corollaries (`main.tex:720-767`) -/

/-- Every ω-language in `𝓛_{PA, PA}^ω` is SPBA-recognizable (`fig:overview`, `thm:lpapa`). -/
theorem isLSPBA_of_isLPAPA {α : Type*} [Inhabited α] {L : ωLanguage α} (hL : IsLPAPA L) :
    IsLSPBA L := by
  rcases (lpapa_characterization L).mp hL with ⟨Q, hQ, d, A, _, hlang⟩
  exact (isLSPBA_iff L).mpr ⟨Q, hQ, d, A, hlang⟩

/-- Strict inclusion `ω-Reg ⊊ 𝓛_RPBA` (`fig:overview`). -/
theorem omegaRegular_ssubset_rpba :
    (∀ L : ωLanguage (Fin 2), L.IsRegular → IsLRPBA L) ∧
      ∃ L : ωLanguage (Fin 2), IsLRPBA L ∧ ¬ L.IsRegular := by
  refine ⟨fun _ h ↦ isLRPBA_of_isOmegaRegular h, ?_⟩
  rcases exists_rpa_not_lregpa with ⟨L, hrpa, hnot⟩
  refine ⟨L, isLRPBA_of_isLRPA hrpa, fun hreg ↦ hnot ?_⟩
  exact isLRegPA_of_isLRegReg ((isLRegReg_iff_isRegular L).mpr hreg)

/-- Strict inclusion `ω-Reg ⊊ 𝓛_{Reg, PA}^ω` (`fig:overview`). -/
theorem omegaRegular_ssubset_lregpa :
    (∀ L : ωLanguage (Fin 2), L.IsRegular → IsLRegPA L) ∧
      ∃ L : ωLanguage (Fin 2), IsLRegPA L ∧ ¬ L.IsRegular := by
  refine ⟨fun L h ↦ isLRegPA_of_isLRegReg ((isLRegReg_iff_isRegular L).mpr h), ?_⟩
  rcases exists_lregpa_not_ppba_not_omegaRegular with ⟨L, hregpa, _, hnotreg⟩
  exact ⟨L, hregpa, hnotreg⟩

/-- Strict inclusion `𝓛_{Reg, PA}^ω ⊊ 𝓛_{PA, PA}^ω` (`fig:overview`). -/
theorem lregpa_ssubset_lpapa :
    (∀ L : ωLanguage (Fin 4), IsLRegPA L → IsLPAPA L) ∧
      ∃ L : ωLanguage (Fin 4), IsLPAPA L ∧ ¬ IsLRegPA L :=
  ⟨fun _ h ↦ isLPAPA_of_isLRegPA h, exists_lpapa_not_lregpa⟩

/-- Incomparability of `𝓛_RPA` and `ω-Reg` (`fig:overview`, `lem:RPAregular`, Obs. 6.1(1)). -/
theorem rpa_incomparable_omegaRegular :
    (∃ L : ωLanguage (Fin 2), L.IsRegular ∧ ¬ IsLRPA L) ∧
      (∃ L : ωLanguage (Fin 2), IsLRPA L ∧ ¬ L.IsRegular) := by
  refine ⟨exists_omegaRegular_not_rpa, ?_⟩
  rcases exists_rpa_not_lregpa with ⟨L, hrpa, hnot⟩
  exact ⟨L, hrpa, fun hreg ↦ hnot (isLRegPA_of_isLRegReg ((isLRegReg_iff_isRegular L).mpr hreg))⟩

/-- Incomparability of `𝓛_RPA` and `𝓛_{Reg, PA}^ω` (`fig:overview`). -/
theorem rpa_incomparable_lregpa :
    (∃ L : ωLanguage (Fin 2), IsLRPA L ∧ ¬ IsLRegPA L) ∧
      (∃ L : ωLanguage (Fin 2), IsLRegPA L ∧ ¬ IsLRPA L) := by
  refine ⟨exists_rpa_not_lregpa, ?_⟩
  rcases exists_omegaRegular_not_rpa with ⟨L, hreg, hnotrpa⟩
  exact ⟨L, isLRegPA_of_isLRegReg ((isLRegReg_iff_isRegular L).mpr hreg), hnotrpa⟩

/-- Incomparability of `𝓛_PPBA` and `𝓛_{Reg, PA}^ω` (`fig:overview`, Obs. 6.1(1, 3)). -/
theorem ppba_incomparable_lregpa :
    (∃ L : ωLanguage (Fin 2), IsLPPBA L ∧ ¬ IsLRegPA L) ∧
      (∃ L : ωLanguage (Fin 2), IsLRegPA L ∧ ¬ IsLPPBA L) := by
  refine ⟨?_, ?_⟩
  · rcases exists_rpa_not_lregpa with ⟨L, hrpa, hnot⟩
    exact ⟨L, isLPPBA_of_isLRPBA (isLRPBA_of_isLRPA hrpa), hnot⟩
  · rcases exists_lregpa_not_ppba_not_omegaRegular with ⟨L, hregpa, hnotppba, _⟩
    exact ⟨L, hregpa, hnotppba⟩

/-! ### Unconditional Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Concrete 2-state witness SPBA over `Fin 2` (non-leaf initial state `0`, leaf accepting state
`1` with nonzero transition vector) used to prove joint non-vacuity of the structural predicates. -/
private def witnessSPBA : ParikhAutomaton (Fin 2) (Fin 2) 1 where
  init := 0
  transitions := {⟨0, 0, 0, 1⟩, ⟨1, 1, ![1], 1⟩}
  finite_transitions := (Set.finite_singleton _).insert _
  accept := {1}
  target := Set.univ
  semilinear_target := by
    have : (Set.univ : Set (Fin 1 → ℕ)) = (0 : Fin 1 → ℕ) +ᵥ
        (AddSubmonoid.closure ({![1]} : Set (Fin 1 → ℕ)) : Set (Fin 1 → ℕ)) := by
      ext v
      simp only [Set.mem_univ, zero_vadd, SetLike.mem_coe, AddSubmonoid.mem_closure_singleton,
        true_iff]
      refine ⟨v 0, ?_⟩
      ext i; fin_cases i; simp
    exact IsLinearSet.isSemilinearSet ⟨0, {![1]}, Set.finite_singleton _, this⟩

private theorem witnessSPBA_props :
    witnessSPBA.HasLeafAccepting ∧ witnessSPBA.HasUniqueLeafEntry ∧
      witnessSPBA.HasLeafOnlyNonzeroVec ∧
      ¬ DigraphIsLeafSCC witnessSPBA.underlyingDigraph
          (digraphToSCC witnessSPBA.underlyingDigraph 0) ∧
      ∃ w, w ∈ witnessSPBA.spbaLanguage := by
  let t₀ : LabeledTransition (Fin 2) (Fin 2) 1 := ⟨0, 0, 0, 1⟩
  let t₁ : LabeledTransition (Fin 2) (Fin 2) 1 := ⟨1, 1, ![1], 1⟩
  have hno10 : ¬ DigraphReaches witnessSPBA.underlyingDigraph 1 0 := by
    intro h
    have hall1 : ∀ {p q : Fin 2},
        DigraphReaches witnessSPBA.underlyingDigraph p q → p = 1 → q = 1 := by
      intro p q hr
      rw [digraphReaches_iff] at hr
      induction hr with
      | refl => exact id
      | tail _ hadj ih =>
        intro hp
        have hq1 := ih hp; subst hq1
        rw [ParikhAutomaton.underlyingDigraph_adj] at hadj
        rcases hadj with ⟨a, v, hmem⟩
        simp only [witnessSPBA, Set.mem_insert_iff, Set.mem_singleton_iff,
          LabeledTransition.mk.injEq] at hmem
        rcases hmem with ⟨h, _, _, _⟩ | ⟨_, _, _, rfl⟩
        · cases h
        · rfl
    exact absurd (hall1 h rfl) (by decide)
  have hreach01 : DigraphReaches witnessSPBA.underlyingDigraph 0 1 :=
    digraphReaches_single
      ((ParikhAutomaton.underlyingDigraph_adj witnessSPBA 0 1).mpr ⟨0, 0, Or.inl rfl⟩)
  have hleaf1 : DigraphIsLeafSCC witnessSPBA.underlyingDigraph
      (digraphToSCC witnessSPBA.underlyingDigraph 1) := by
    rw [digraphIsLeafSCC_mk_iff]
    intro p q hp hq
    rw [digraphSameSCC_iff] at hp ⊢
    have hp1 : p = 1 := by
      fin_cases p
      · exact (hno10 hp.1).elim
      · rfl
    subst hp1
    have hq1 : q = 1 := by
      rw [ParikhAutomaton.underlyingDigraph_adj] at hq
      rcases hq with ⟨_, _, hmem⟩
      simp only [witnessSPBA, Set.mem_insert_iff, Set.mem_singleton_iff,
        LabeledTransition.mk.injEq] at hmem
      rcases hmem with ⟨h, _, _, _⟩ | ⟨_, _, _, rfl⟩
      · cases h
      · rfl
    subst hq1
    exact ⟨digraphReaches_refl _ _, digraphReaches_refl _ _⟩
  have hnotleaf0 : ¬ DigraphIsLeafSCC witnessSPBA.underlyingDigraph
      (digraphToSCC witnessSPBA.underlyingDigraph 0) := by
    intro h
    have hs := digraphIsLeafSCC_reaches_closed h hreach01
    rw [digraphSameSCC_iff] at hs
    exact hno10 hs.2
  have hLA : witnessSPBA.HasLeafAccepting := by
    rw [ParikhAutomaton.hasLeafAccepting_iff]
    refine ⟨fun q hq ↦ ?_, fun q₁ hq₁ q₂ hq₂ _ ↦ ?_⟩
    · have hq1 : q = 1 := hq; subst hq1; exact hleaf1
    · have h1 : q₁ = 1 := hq₁; have h2 : q₂ = 1 := hq₂; rw [h1, h2]
  have hU : witnessSPBA.HasUniqueLeafEntry := by
    rw [ParikhAutomaton.hasUniqueLeafEntry_iff]
    refine ⟨hLA, fun p a v q _ hl _ ↦ ?_⟩
    fin_cases q
    · exact (hnotleaf0 hl).elim
    · rfl
  have hLV : witnessSPBA.HasLeafOnlyNonzeroVec := by
    rw [ParikhAutomaton.hasLeafOnlyNonzeroVec_iff]
    intro t hmem hv
    simp only [witnessSPBA, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl
    · exact (hv rfl).elim
    · exact ⟨hleaf1, rfl⟩
  refine ⟨hLA, hU, hLV, hnotleaf0, (0 : Fin 2) ::ω ωSequence.const 1, ?_⟩
  rw [ParikhAutomaton.mem_spbaLanguage_iff]
  let r : ωSequence (LabeledTransition (Fin 2) (Fin 2) 1) := t₀ ::ω ωSequence.const t₁
  have hrun : OmegaRun witnessSPBA.transitions witnessSPBA.init
      ((0 : Fin 2) ::ω ωSequence.const 1) r := by
    refine ⟨rfl, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
    · cases n <;> rfl
    · cases n <;> rfl
    · cases n with
      | zero => exact Or.inl rfl
      | succ _ => exact Or.inr rfl
  refine ⟨r, hrun,
    (ParikhAutomaton.spbaAccepts_iff witnessSPBA r).mpr ⟨id, rfl, strictMono_id, ?_, ?_⟩⟩
  · intro i hi
    change runState r i = 1 ↔ ∃ m, i = m + 1
    cases i with
    | zero => omega
    | succ m => exact ⟨fun _ ↦ ⟨m, rfl⟩, fun _ ↦ rfl⟩
  · intro _; trivial

/-- Joint non-vacuity witness for `HasLeafAccepting`, `HasUniqueLeafEntry`, and
`HasLeafOnlyNonzeroVec` on a non-trivial 2-state SPBA over `Fin 2` with nonempty language. -/
theorem nonvacuous_hasLeafAccepting_hasUniqueLeafEntry :
    ∃ (A : ParikhAutomaton (Fin 2) (Fin 2) 1),
      A.HasLeafAccepting ∧ A.HasUniqueLeafEntry ∧ A.HasLeafOnlyNonzeroVec ∧
        ∃ w, w ∈ A.spbaLanguage := by
  rcases witnessSPBA_props with ⟨hLA, hU, hLV, _, hw⟩
  exact ⟨witnessSPBA, hLA, hU, hLV, hw⟩

/-- Joint non-vacuity witness for `MultiInitParikhAutomaton` with `HasUniqueLeafEntryOrInit` and
`HasLeafOnlyNonzeroVec`, having both a non-leaf initial state `0` and an accepting leaf initial
state `1`, with nonempty recognized ω-language. -/
theorem nonvacuous_multiInit_lregpa :
    ∃ (A : MultiInitParikhAutomaton (Fin 2) (Fin 2) 1),
      A.HasUniqueLeafEntryOrInit ∧ A.HasLeafOnlyNonzeroVec ∧ ∃ w, w ∈ A.spbaLanguage := by
  rcases witnessSPBA_props with ⟨_, hU, hLV, hnotleaf0, w, hw⟩
  let A : MultiInitParikhAutomaton (Fin 2) (Fin 2) 1 := {
    init := {0, 1}
    transitions := witnessSPBA.transitions
    finite_transitions := witnessSPBA.finite_transitions
    accept := witnessSPBA.accept
    target := witnessSPBA.target
    semilinear_target := witnessSPBA.semilinear_target
  }
  have hGeq : A.underlyingDigraph = witnessSPBA.underlyingDigraph := by
    rw [A.underlyingDigraph_eq, witnessSPBA.underlyingDigraph_eq]
  have hU' : A.HasUniqueLeafEntryOrInit := by
    rw [MultiInitParikhAutomaton.hasUniqueLeafEntryOrInit_iff, hGeq]
    rw [ParikhAutomaton.hasUniqueLeafEntry_iff, ParikhAutomaton.hasLeafAccepting_iff] at hU
    refine ⟨hU.1.1, hU.1.2, hU.2, fun q hq hl ↦ ?_⟩
    rcases hq with rfl | rfl
    · exact (hnotleaf0 hl).elim
    · rfl
  refine ⟨A, hU', (MultiInitParikhAutomaton.hasLeafOnlyNonzeroVec_iff A).mpr
    (hGeq ▸ (ParikhAutomaton.hasLeafOnlyNonzeroVec_iff witnessSPBA).mp hLV), w, ?_⟩
  rw [MultiInitParikhAutomaton.mem_spbaLanguage_iff]
  rw [ParikhAutomaton.mem_spbaLanguage_iff] at hw
  rcases hw with ⟨r, hr, hacc⟩
  exact ⟨0, Or.inl rfl, r, hr, (MultiInitParikhAutomaton.spbaAccepts_iff A r).mpr
    ((ParikhAutomaton.spbaAccepts_iff witnessSPBA r).mp hacc)⟩

/-- Joint non-vacuity witness for `GeneralizedBuchiAutomaton` and
`GeneralizedTransitionBuchiAutomaton` on concrete 2-state automata over `Fin 2` with two distinct
acceptance components and nonempty recognized ω-languages. -/
theorem nonvacuous_gba_gtba :
    (∃ (G : GeneralizedBuchiAutomaton (Fin 2) (Fin 2)),
      G.acceptSets.Finite ∧ (∃ F₁ ∈ G.acceptSets, ∃ F₂ ∈ G.acceptSets, F₁ ≠ F₂) ∧
        ∃ w, w ∈ G.language) ∧
    (∃ (T : GeneralizedTransitionBuchiAutomaton (Fin 2) (Fin 2)),
      T.transitions.Finite ∧ T.acceptTransSets.Finite ∧
        (∃ T₁ ∈ T.acceptTransSets, ∃ T₂ ∈ T.acceptTransSets, T₁ ≠ T₂) ∧
        ∃ w, w ∈ T.language) := by
  let tr₀ : Transition (Fin 2) (Fin 2) := ⟨0, 0, 1⟩
  let tr₁ : Transition (Fin 2) (Fin 2) := ⟨1, 1, 0⟩
  let Δ : Set (Transition (Fin 2) (Fin 2)) := {tr₀, tr₁}
  let w : ωSequence (Fin 2) := ⟨fun n ↦ if n % 2 = 0 then 0 else 1⟩
  let r : ωSequence (Transition (Fin 2) (Fin 2)) := ⟨fun n ↦ if n % 2 = 0 then tr₀ else tr₁⟩
  have hrun : UnlabeledOmegaRun Δ 0 w r := by
    refine ⟨rfl, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
    · change (if n % 2 = 0 then tr₀ else tr₁).dst = (if (n + 1) % 2 = 0 then tr₀ else tr₁).src
      by_cases h : n % 2 = 0
      · simp [h, show (n + 1) % 2 ≠ 0 by omega, tr₀, tr₁]
      · simp [h, show (n + 1) % 2 = 0 by omega, tr₀, tr₁]
    · change (if n % 2 = 0 then tr₀ else tr₁).sym = if n % 2 = 0 then 0 else 1
      split_ifs <;> rfl
    · change (if n % 2 = 0 then tr₀ else tr₁) ∈ Δ
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
  refine ⟨⟨⟨0, Δ, {{0}, {1}}⟩, (Set.finite_singleton _).insert _,
      ⟨{0}, Or.inl rfl, {1}, Or.inr rfl, fun h ↦ by
        have : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := h ▸ rfl
        cases this⟩, w, ?_⟩,
    ⟨⟨0, Δ, {{tr₀}, {tr₁}}⟩, (Set.finite_singleton _).insert _, (Set.finite_singleton _).insert _,
      ⟨{tr₀}, Or.inl rfl, {tr₁}, Or.inr rfl, fun h ↦ by
        have hmem : tr₀ ∈ ({tr₁} : Set (Transition (Fin 2) (Fin 2))) := h ▸ rfl
        have hsrc : tr₀.src = tr₁.src := congrArg Transition.src hmem
        cases hsrc⟩, w, ?_⟩⟩
  · rw [GeneralizedBuchiAutomaton.mem_language_iff]
    refine ⟨r, hrun, fun F hF ↦ ?_⟩
    rw [Filter.frequently_atTop]
    rcases hF with rfl | rfl
    · intro N; refine ⟨2 * N + 1, by omega, ?_⟩
      change (if (2 * N + 1) % 2 = 0 then tr₀ else tr₁).dst = 0
      simp [tr₁]
    · intro N; refine ⟨2 * N, by omega, ?_⟩
      change (if (2 * N) % 2 = 0 then tr₀ else tr₁).dst = 1
      simp [tr₀]
  · rw [GeneralizedTransitionBuchiAutomaton.mem_language_iff]
    refine ⟨r, hrun, fun T hT ↦ ?_⟩
    rw [Filter.frequently_atTop]
    rcases hT with rfl | rfl
    · intro N; refine ⟨2 * N, by omega, ?_⟩
      change (if (2 * N) % 2 = 0 then tr₀ else tr₁) = tr₀
      simp
    · intro N; refine ⟨2 * N + 1, by omega, ?_⟩
      change (if (2 * N + 1) % 2 = 0 then tr₀ else tr₁) = tr₁
      simp

end Papers.arxiv_2302_04087
