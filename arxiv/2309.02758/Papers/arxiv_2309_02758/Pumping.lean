module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Maletti, Nils Oskar Nuernbergk,
   "Pumping Lemmata for Recognizable Weighted Languages over Artinian Semirings",
   arXiv:2309.02758, https://arxiv.org/abs/2309.02758, DOI:
   https://doi.org/10.4204/EPTCS.386.13. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Mathlib.Computability.Language
public import Papers.arxiv_2309_02758.Defs
public import Papers.arxiv_2309_02758.Pseudoregular
public import Papers.arxiv_2309_02758.Semimodules

import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Pumping Lemmata for Recognizable Weighted Languages

Formalizes Section 5 of Andreas Maletti and Nils Oskar Nuernbergk, *Pumping Lemmata for
Recognizable Weighted Languages over Artinian Semirings* (`arXiv:2309.02758`), except for
Theorem 5.7 (Reutenauer's infinite-alphabet vector-space theorem), which is formalized in
`Papers.arxiv_2309_02758.Reutenauer`.

## Main definitions

- `quasipowerBound`: explicit bound `N_r` from Section 5
  (`N_0 = 1`, `N_{r+1} = N_r · (1 + |Σ|^{N_r})`).
- `booleanIndicator`: indicator weighted language `FreeMonoid α → BooleanSemiring` of a language.

## Main results

- `classic_pumping_lemma`, `isRegular_iff_isRecognizable_boolean`: Theorem 5.1 (`thm:classic`)
  and the exact equivalence between `Language.IsRegular` and recognizability over `BooleanSemiring`.
- `exists_subword_isQuasipower`, `exists_subword_isQuasipower_of_finite`: Lemma 5.3 (`quasipower`).
- `exists_subword_isPseudoregular_of_isQuasipower`: Lemma 5.4 (`quasi=pseudo`).
- `pumping_lemma_of_hasFiniteLength`: Theorem 5.5 (`pumping1`).
- `pumping_lemma_of_isArtinianSemiring`: Corollary of Theorem 5.5 (`cor:pump`, unnumbered).
- `not_isRecognizable_anbn`: Example 5.6, showing `{a^n b^n | n ∈ ℕ}` is not the support of any
  recognizable weighted language over an Artinian semiring.
- `pumping_lemma_pow_of_hasFiniteLength`, `pumping_lemma_pow_of_hasFiniteLength_letter`,
  `pumping_lemma_pow_counterexample_empty`: Theorem 5.8 (repaired with `b ≠ 1`, single-letter
  corollary, and counterexample showing `b ≠ 1` is necessary when `b ∈ α*`).
- `pumping_lemma_of_finite_semiring_rep`, `pumping_lemma_of_finite_semiring`: Theorem 5.9
  for finite semirings and possibly infinite alphabets.
- `dualNumber_rat_pumping_witness`: non-degenerate intended-domain joint-hypothesis witness over
  `DualNumber ℚ` (`ℚ[x]/(x^2)`).
-/

public section

namespace Papers.arxiv_2309_02758

universe u v w

private theorem freeMonoid_ext_toList {α : Type u} {u v : FreeMonoid α}
    (h : FreeMonoid.toList u = FreeMonoid.toList v) : u = v := by
  rw [← FreeMonoid.ofList_toList u, ← FreeMonoid.ofList_toList v, h]

private theorem list_take_add {α : Type u} (l : List α) (a b : ℕ) :
    l.take (a + b) = l.take a ++ (l.drop a).take b := by
  induction l generalizing a b with
  | nil => simp
  | cons x xs ih =>
    cases a with
    | zero => simp
    | succ a =>
      simp only [Nat.succ_add, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      exact congrArg (List.cons x) (ih a b)

/-! ### Theorem 5.1 (`thm:classic`): Classical pumping lemma and Boolean-semiring bridge -/

section ClassicPumping

/-- Theorem 5.1 (`thm:classic`, after Rabin–Scott [PUMP, Lemma 2]): For every recognizable
(regular) language `L`, there exists `n ∈ ℕ` such that every word `w ∈ L` with `|w| ≥ n` admits
a factorization `w = u x v` with `x ≠ ε` and `u x^k v ∈ L` for all `k ∈ ℕ`. -/
theorem classic_pumping_lemma {α : Type u} {L : Language α} (hL : L.IsRegular) :
    ∃ n : ℕ, ∀ w ∈ L, n ≤ w.length →
      ∃ u x v : List α, w = u ++ x ++ v ∧ x ≠ [] ∧
        ∀ k : ℕ, u ++ (List.replicate k x).flatten ++ v ∈ L := by
  obtain ⟨σ, _, M, rfl⟩ := Language.isRegular_iff.{u, 0}.mp hL
  refine ⟨Fintype.card σ, fun w hw hlen ↦ ?_⟩
  obtain ⟨u, x, v, hsplit, _, hx_ne, hstar⟩ := M.pumping_lemma hw hlen
  refine ⟨u, x, v, hsplit, hx_ne, fun k ↦ hstar ?_⟩
  have hxk : (List.replicate k x).flatten ∈ KStar.kstar ({x} : Language α) := by
    rw [Language.mem_kstar]
    refine ⟨List.replicate k x, rfl, fun y hy ↦ ?_⟩
    exact Set.mem_singleton_iff.mpr (List.eq_of_mem_replicate hy)
  exact Language.append_mem_mul (Language.append_mem_mul rfl hxk) rfl

/-- Indicator weighted language `α* → 𝔹` of a classical language `L : Language α`. -/
noncomputable def booleanIndicator {α : Type u} (L : Language α) :
    FreeMonoid α → BooleanSemiring := by
  classical
  exact fun w ↦ if FreeMonoid.toList w ∈ L then 1 else 0

theorem booleanIndicator_apply_eq_one_iff {α : Type u} (L : Language α) (w : FreeMonoid α) :
    booleanIndicator L w = 1 ↔ FreeMonoid.toList w ∈ L := by
  classical
  change (if FreeMonoid.toList w ∈ L then (1 : BooleanSemiring) else 0) = 1 ↔ _
  split_ifs with h
  · simp [h]
  · simp [h, zero_ne_one]

/-- Bridge between classical recognizable languages (`Language.IsRegular`) and weighted
recognizability over `BooleanSemiring` (Section 1 & Section 2). -/
theorem isRegular_iff_isRecognizable_boolean {α : Type u} (L : Language α) :
    L.IsRegular ↔ IsRecognizable (booleanIndicator L) := by
  classical
  constructor
  · intro hL
    obtain ⟨σ, _, M, hM⟩ := Language.isRegular_iff.{u, 0}.mp hL
    let stepLin : α → Module.End BooleanSemiring (σ → BooleanSemiring) := fun a ↦
      { toFun := fun v q ↦ v (M.step q a)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let rep : LinearRepresentation α BooleanSemiring σ :=
      { input :=
          { toFun := fun v ↦ v M.start
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        output := fun q ↦ if q ∈ M.accept then 1 else 0
        transition := FreeMonoid.lift stepLin }
    have htrans_list : ∀ (l : List α) (v : σ → BooleanSemiring) (q : σ),
        rep.transition (FreeMonoid.ofList l) v q = v (M.evalFrom q l) := by
      intro l
      induction l with
      | nil =>
        intro v q
        simp [rep, DFA.evalFrom]
      | cons a l ih =>
        intro v q
        have hmul : FreeMonoid.ofList (a :: l) = FreeMonoid.of a * FreeMonoid.ofList l := rfl
        rw [hmul, map_mul, mul_apply_eq_comp]
        change (rep.transition (FreeMonoid.ofList l) v) (M.step q a) = _
        rw [ih v (M.step q a)]
        simp [DFA.evalFrom]
    have hrep_σ : rep.Represents (booleanIndicator L) := by
      rw [LinearRepresentation.represents_iff]
      intro w
      rw [LinearRepresentation.eval_eq]
      change (if FreeMonoid.toList w ∈ L then (1 : BooleanSemiring) else 0) =
        rep.transition w rep.output M.start
      have hw : w = FreeMonoid.ofList (FreeMonoid.toList w) := (FreeMonoid.ofList_toList w).symm
      conv_rhs => rw [hw]
      rw [htrans_list (FreeMonoid.toList w) rep.output M.start]
      simp [rep, ← hM, DFA.mem_accepts, DFA.eval]
    rw [isRecognizable_iff]
    let e := Fintype.equivFin σ
    refine ⟨Fintype.card σ, rep.reindex e, ?_⟩
    rw [LinearRepresentation.represents_iff]
    intro w
    rw [LinearRepresentation.eval_reindex, hrep_σ.apply w]
  · intro hrec
    rw [isRecognizable_iff] at hrec
    rcases hrec with ⟨n, rep, hrep⟩
    rw [Language.isRegular_iff.{u, 0}]
    let M : DFA α (Fin n → BooleanSemiring) :=
      { step := fun s a q ↦ ∑ p : Fin n, s p * rep.transition (FreeMonoid.of a) (Pi.single q 1) p
        start := fun q ↦ rep.input (Pi.single q 1)
        accept := {s | (∑ q : Fin n, s q * rep.output q) = 1} }
    have heval : ∀ (l : List α) (q : Fin n),
        M.evalFrom M.start l q =
          rep.input (rep.transition (FreeMonoid.ofList l) (Pi.single q 1)) := by
      intro l
      induction l using List.reverseRecOn with
      | nil =>
        intro q
        simp [M, DFA.evalFrom]
      | append_singleton l a ih =>
        intro q
        rw [DFA.evalFrom_of_append]
        have hstep1 : M.evalFrom (M.evalFrom M.start l) [a] = M.step (M.evalFrom M.start l) a := rfl
        rw [hstep1]
        change (∑ p : Fin n, M.evalFrom M.start l p *
            rep.transition (FreeMonoid.of a) (Pi.single q 1) p) = _
        have hmul : FreeMonoid.ofList (l ++ [a]) = FreeMonoid.ofList l * FreeMonoid.of a := by
          apply freeMonoid_ext_toList; simp
        rw [hmul, map_mul, mul_apply_eq_comp]
        have hvec : rep.transition (FreeMonoid.of a) (Pi.single q 1) =
            ∑ p : Fin n, (rep.transition (FreeMonoid.of a) (Pi.single q 1) p) •
              Pi.single p (1 : BooleanSemiring) := by
          ext r
          simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hvec, map_sum, map_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [map_smul, map_smul, smul_eq_mul, ih p, mul_comm]
    refine ⟨Fin n → BooleanSemiring, inferInstance, M, ?_⟩
    ext l
    rw [DFA.mem_accepts, DFA.eval]
    change (∑ q : Fin n, M.evalFrom M.start l q * rep.output q) = 1 ↔ l ∈ L
    have hsum : (∑ q : Fin n, M.evalFrom M.start l q * rep.output q) =
        rep.eval (FreeMonoid.ofList l) := by
      rw [LinearRepresentation.eval_eq]
      have hout : rep.output = ∑ q : Fin n, rep.output q • Pi.single q (1 : BooleanSemiring) := by
        ext r
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hout, map_sum, map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_smul, map_smul, smul_eq_mul, heval l q, mul_comm]
    rw [hsum, ← hrep.apply (FreeMonoid.ofList l), booleanIndicator_apply_eq_one_iff]

end ClassicPumping

/-! ### Lemma 5.3 (`quasipower`) and Lemma 5.4 (`quasi=pseudo`) -/

section Quasipowers

/-- Recursive length bound `N_r` from Section 5: `N_0 = 1`, `N_{r+1} = N_r · (1 + m^{N_r})`. -/
def quasipowerBound (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => quasipowerBound m r * (1 + m ^ quasipowerBound m r)

/-- Lemma 5.3 (`quasipower`, after Schützenberger [SCHUTZ61] / Reutenauer [REUT80, Lemma 2]):
For a finite alphabet `α` and `r ∈ ℕ`, every word `w ∈ α*` with `|w| ≥ N_r` contains a subword
that is a quasipower of order `r`. -/
theorem exists_subword_isQuasipower {α : Type u} [Fintype α] :
    ∀ (r : ℕ) (w : FreeMonoid α),
      quasipowerBound (Fintype.card α) r ≤ wordLength w →
      ∃ u : FreeMonoid α, IsSubword u w ∧ IsQuasipower r u := by
  intro r
  induction r with
  | zero =>
    intro w hlen
    have h1 : 1 ≤ wordLength w := by simpa [quasipowerBound] using hlen
    have hw : w ≠ 1 := wordLength_pos_iff.mp (by omega)
    exact ⟨w, IsSubword.refl w, IsQuasipower.zero hw⟩
  | succ r ih =>
    intro w hlen
    set m := Fintype.card α
    set N := quasipowerBound m r
    set K := 1 + m ^ N
    have hNK : N * K ≤ (FreeMonoid.toList w).length := by
      simpa [quasipowerBound, wordLength_eq, m, N, K] using hlen
    let blockFn : Fin K → (Fin N → α) :=
      fun t j ↦ (FreeMonoid.toList w)[t.val * N + j.val]'(by
        have h1 : t.val * N + j.val < (t.val + 1) * N := by
          rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left j.isLt _
        have h2 : (t.val + 1) * N ≤ K * N := Nat.mul_le_mul_right N t.isLt
        have h3 : K * N = N * K := Nat.mul_comm K N
        omega)
    have hcard : Fintype.card (Fin N → α) < Fintype.card (Fin K) := by
      simp only [Fintype.card_fun, Fintype.card_fin, K, m]
      omega
    obtain ⟨t₁, t₂, htne, hteq⟩ := Fintype.exists_ne_map_eq_of_card_lt blockFn hcard
    have hlt_or : t₁.val < t₂.val ∨ t₂.val < t₁.val :=
      lt_or_gt_of_ne fun h ↦ htne (Fin.ext h)
    obtain ⟨i, j, hij, hbij⟩ : ∃ i j : Fin K, i.val < j.val ∧ blockFn i = blockFn j := by
      rcases hlt_or with h | h
      · exact ⟨t₁, t₂, h, hteq⟩
      · exact ⟨t₂, t₁, h, hteq.symm⟩
    let blockWord : Fin K → FreeMonoid α :=
      fun t ↦ FreeMonoid.ofList (((FreeMonoid.toList w).drop (t.val * N)).take N)
    have hblock_len : ∀ t : Fin K,
        ((FreeMonoid.toList w).drop (t.val * N) |>.take N).length = N := by
      intro t
      have h1 : (t.val + 1) * N ≤ K * N := Nat.mul_le_mul_right N t.isLt
      have h2 : K * N = N * K := Nat.mul_comm K N
      rw [Nat.add_mul, one_mul] at h1
      rw [List.length_take, List.length_drop]
      omega
    have hblock_eq : blockWord i = blockWord j := by
      apply freeMonoid_ext_toList
      simp only [blockWord]
      refine List.ext_getElem (by rw [hblock_len i, hblock_len j]) fun n h1 h2 ↦ ?_
      have hn : n < N := by rwa [hblock_len i] at h1
      have hfun := congrFun hbij ⟨n, hn⟩
      simpa [blockFn, List.getElem_take, List.getElem_drop] using hfun
    have hbi_len : N ≤ wordLength (blockWord i) := by
      simp [blockWord, hblock_len i]
    obtain ⟨u, husub, huq⟩ := ih (blockWord i) hbi_len
    rw [isSubword_iff] at husub
    rcases husub with ⟨p₁, q₁, hbi_split⟩
    let spanWord : FreeMonoid α :=
      FreeMonoid.ofList (((FreeMonoid.toList w).drop (i.val * N)).take ((j.val - i.val + 1) * N))
    let midWord : FreeMonoid α :=
      FreeMonoid.ofList
        (((FreeMonoid.toList w).drop ((i.val + 1) * N)).take ((j.val - i.val - 1) * N))
    have hspan_split : spanWord = blockWord i * midWord * blockWord j := by
      apply freeMonoid_ext_toList
      simp only [spanWord, blockWord, midWord, FreeMonoid.toList_mul]
      have hsum1 : (j.val - i.val + 1) * N = N + ((j.val - i.val - 1) * N + N) := by
        have : j.val - i.val + 1 = 1 + ((j.val - i.val - 1) + 1) := by omega
        rw [this, Nat.add_mul, Nat.add_mul, one_mul]
      rw [hsum1, list_take_add, list_take_add, List.drop_drop, List.drop_drop]
      have ha1 : i.val * N + N = (i.val + 1) * N := by rw [Nat.add_mul, one_mul]
      have ha2 : (i.val + 1) * N + (j.val - i.val - 1) * N = j.val * N := by
        have : i.val + 1 + (j.val - i.val - 1) = j.val := by omega
        rw [← Nat.add_mul, this]
      rw [ha1, ha2, List.append_assoc]
    have hsub_span : IsSubword (u * (q₁ * midWord * p₁) * u) spanWord := by
      rw [isSubword_iff]
      refine ⟨p₁, q₁, ?_⟩
      rw [hspan_split, ← hblock_eq, hbi_split]
      simp [mul_assoc]
    have hspan_sub_w : IsSubword spanWord w :=
      ofList_drop_take_isSubword w (i.val * N) ((j.val - i.val + 1) * N)
    exact ⟨u * (q₁ * midWord * p₁) * u, hsub_span.trans hspan_sub_w, IsQuasipower.succ huq⟩

/-- Lemma 5.3 (`quasipower`, `[Finite α]` existential formulation matching the paper statement). -/
theorem exists_subword_isQuasipower_of_finite {α : Type u} [Finite α] (r : ℕ) :
    ∃ N : ℕ, ∀ w : FreeMonoid α, N ≤ wordLength w →
      ∃ u : FreeMonoid α, IsSubword u w ∧ IsQuasipower r u := by
  classical
  have : Fintype α := Fintype.ofFinite α
  exact ⟨quasipowerBound (Fintype.card α) r, exists_subword_isQuasipower r⟩

/-- Decomposition of a quasipower of order `r` into a nested chain `u_0, ..., u_r` with
`u_{i+1} = u_i v_i u_i`. -/
private theorem exists_chain_of_isQuasipower {α : Type u} :
    ∀ {r : ℕ} {w : FreeMonoid α}, IsQuasipower r w →
      ∃ (u : Fin (r + 1) → FreeMonoid α) (v : Fin r → FreeMonoid α),
        u (Fin.last r) = w ∧
        (∀ i : Fin (r + 1), IsQuasipower i.val (u i)) ∧
        (∀ i : Fin r, u i.succ = u i.castSucc * v i * u i.castSucc) := by
  intro r
  induction r with
  | zero =>
    intro w hw
    refine ⟨fun _ ↦ w, Fin.elim0, rfl, fun i ↦ ?_, fun i ↦ i.elim0⟩
    have hi : i.val = 0 := by omega
    rw [hi]
    exact hw
  | succ r ih =>
    intro w hw
    cases hw with
    | @succ _ u₀ v₀ hu₀ =>
      obtain ⟨u, v, hlast, huq, hstep⟩ := ih hu₀
      refine ⟨Fin.snoc u (u₀ * v₀ * u₀), Fin.snoc v v₀, by simp, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [IsQuasipower.succ hu₀]
        · simpa using huq j
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [Fin.snoc_castSucc, Fin.snoc_last, hlast]
        · have h1 : j.castSucc.succ = j.succ.castSucc := rfl
          rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hstep j

/-- Lemma 5.4 (`quasi=pseudo`, after Jacob [JAC80] / Reutenauer [REUT80, Theorem 1]):
Every word `w ∈ α*` that is a quasipower of order `r = ℓ(M) + 1` contains a nonempty subword
`x ≠ ε` such that `μ(x)` is pseudoregular. -/
theorem exists_subword_isPseudoregular_of_isQuasipower {α : Type u} {S : Type v} {M : Type w}
    [Semiring S] [AddCommMonoid M] [Module S M]
    (hM : HasFiniteLength S M) (μ : FreeMonoid α →* Module.End S M)
    {w : FreeMonoid α} (hw : IsQuasipower ((semimoduleLength S M).toNat + 1) w) :
    ∃ x : FreeMonoid α, x ≠ 1 ∧ IsSubword x w ∧ IsPseudoregular (μ x) := by
  set r := (semimoduleLength S M).toNat + 1
  obtain ⟨u, v, hlast, huq, hstep⟩ := exists_chain_of_isQuasipower hw
  let c : Fin ((semimoduleLength S M).toNat + 2) → Submodule S M :=
    fun i ↦ LinearMap.range (μ (u i))
  have hc : Antitone c := by
    refine Fin.antitone_iff_succ_le.mpr fun i ↦ ?_
    rintro _ ⟨m, rfl⟩
    change μ (u i.succ) m ∈ LinearMap.range (μ (u i.castSucc))
    rw [hstep i, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    exact ⟨μ (v i) (μ (u i.castSucc) m), rfl⟩
  obtain ⟨i, hi⟩ := hM.exists_eq_succ_of_anti c hc
  have hsub_u : ∀ j : Fin (r + 1), IsSubword (u j) w := by
    intro j
    have hrec : ∀ (k : ℕ) (hk : k ≤ r), IsSubword (u ⟨r - k, by omega⟩) w := by
      intro k
      induction k with
      | zero =>
        intro _
        have heq : (⟨r - 0, by omega⟩ : Fin (r + 1)) = Fin.last r := Fin.ext (by simp)
        rw [heq, hlast]
        exact IsSubword.refl w
      | succ k ih =>
        intro hk
        let idx : Fin r := ⟨r - (k + 1), by omega⟩
        have h1 : idx.castSucc = ⟨r - (k + 1), by omega⟩ := rfl
        have h2 : idx.succ = ⟨r - k, by omega⟩ := Fin.ext (by simp [idx]; omega)
        have hstep_idx : u idx.succ = u idx.castSucc * v idx * u idx.castSucc := hstep idx
        have hsub1 : IsSubword (u idx.castSucc) (u idx.succ) := by
          rw [hstep_idx, mul_assoc]
          exact isSubword_mul_left _ _
        rw [h1, h2] at hsub1
        exact hsub1.trans (ih (by omega))
    have hjk : r - (r - j.val) = j.val := by omega
    have hfin : (⟨r - (r - j.val), by omega⟩ : Fin (r + 1)) = j := Fin.ext hjk
    rw [← hfin]
    exact hrec (r - j.val) (by omega)
  let x := v i * u i.castSucc
  have hx_ne : x ≠ 1 := by
    apply wordLength_pos_iff.mp
    rw [wordLength_mul]
    have hpos : 0 < wordLength (u i.castSucc) := wordLength_pos_iff.mpr (huq i.castSucc).ne_one
    omega
  have hx_sub : IsSubword x w := by
    have hx_sub_ui : IsSubword x (u i.succ) := by
      rw [hstep i, mul_assoc]
      exact isSubword_mul_right (u i.castSucc) x
    exact hx_sub_ui.trans (hsub_u i.succ)
  have hx_pseudo : IsPseudoregular (μ x) := by
    rw [isPseudoregular_iff_exists_factor]
    refine ⟨μ (v i), μ (u i.castSucc), map_mul μ _ _, ?_⟩
    have hi' : LinearMap.range (μ (u i.castSucc)) = LinearMap.range (μ (u i.succ)) := hi
    rw [hi', hstep i, map_mul, map_mul]
  exact ⟨x, hx_ne, hx_sub, hx_pseudo⟩

end Quasipowers

/-! ### Theorem 5.5 (`pumping1`), Corollary of Theorem 5.5 (`cor:pump`), and Example 5.6 -/

section MainPumping

/-- Helper: if `x ≠ 1` and `{k | u * x^k * v ∈ S}` is infinite, then `{u * x^k * v | k} ∩ S` is
infinite. -/
private theorem infinite_pumped_inter {α : Type u} {u x v : FreeMonoid α} (hx : x ≠ 1)
    {P : Set (FreeMonoid α)} (hinf : {k : ℕ | u * x ^ k * v ∈ P}.Infinite) :
    ({z : FreeMonoid α | ∃ k : ℕ, z = u * x ^ k * v} ∩ P).Infinite := by
  have hinj : Function.Injective (fun k : ℕ ↦ u * x ^ k * v) := by
    intro k₁ k₂ heq
    have hlen := congrArg wordLength heq
    simp only [wordLength_mul, wordLength_pow] at hlen
    have hxpos : 0 < wordLength x := wordLength_pos_iff.mpr hx
    have hmul : k₁ * wordLength x = k₂ * wordLength x := by omega
    exact Nat.eq_of_mul_eq_mul_right hxpos hmul
  have himg := hinf.image (f := fun k : ℕ ↦ u * x ^ k * v) hinj.injOn
  refine himg.mono ?_
  rintro z ⟨k, hk, rfl⟩
  exact ⟨⟨k, rfl⟩, hk⟩

/-- Theorem 5.5 (`pumping1`, after Jacob [JAC80, Thm. 5] / Reutenauer [REUT80, Thm. 2]):
Let `α` be a finite alphabet and `(Q, in, out, μ)` a linear representation of `L : α* → S`.
If `S^Q` has finite length, then there exists `N ∈ ℕ` such that every `w ∈ supp L` with
`|w| ≥ N` admits a factorization `w = u x v` with `x ≠ ε` and `{u x^k v | k ∈ ℕ} ∩ supp L`
infinite. -/
theorem pumping_lemma_of_hasFiniteLength {α : Type u} [Finite α] {S : Type v} [CommSemiring S]
    {Q : Type w} [Finite Q] (rep : LinearRepresentation α S Q) {L : FreeMonoid α → S}
    (hrep : rep.Represents L) (hfin : HasFiniteLength S (Q → S)) :
    ∃ N : ℕ, ∀ w ∈ Function.support L, N ≤ wordLength w →
      ∃ u x v : FreeMonoid α, w = u * x * v ∧ x ≠ 1 ∧
        ({z : FreeMonoid α | ∃ k : ℕ, z = u * x ^ k * v} ∩ Function.support L).Infinite := by
  obtain ⟨N, hN⟩ :=
    exists_subword_isQuasipower_of_finite (α := α) ((semimoduleLength S (Q → S)).toNat + 1)
  have hDual : HasFiniteLength S (Module.Dual S (Q → S)) :=
    (hasFiniteLength_congr (piDualEquiv S Q)).mpr hfin
  refine ⟨N, fun w hw hlen ↦ ?_⟩
  obtain ⟨q, hqsub, hqq⟩ := hN w hlen
  obtain ⟨x, hx1, hxsub, hxpseudo⟩ :=
    exists_subword_isPseudoregular_of_isQuasipower hfin rep.transition hqq
  have hxsub_w : IsSubword x w := hxsub.trans hqsub
  rw [isSubword_iff] at hxsub_w
  rcases hxsub_w with ⟨u, v, hw_eq⟩
  let f : Module.Dual S (Q → S) := rep.input.comp (rep.transition u)
  let out' : Q → S := rep.transition v rep.output
  have h1 : f (rep.transition x out') ≠ 0 := by
    have heq : f (rep.transition x out') = L w := by
      rw [hrep.apply w, LinearRepresentation.eval_eq, hw_eq, map_mul, map_mul,
        mul_apply_eq_comp, mul_apply_eq_comp]
      rfl
    rw [heq]
    exact hw
  have hinf_k : {k : ℕ | f ((rep.transition x ^ k) out') ≠ 0}.Infinite :=
    pseudoregular_seq_infinite hDual hxpseudo f out' h1
  have hinf_L : {k : ℕ | u * x ^ k * v ∈ Function.support L}.Infinite := by
    refine hinf_k.mono fun k hk ↦ ?_
    change L (u * x ^ k * v) ≠ 0
    have heq : f ((rep.transition x ^ k) out') = L (u * x ^ k * v) := by
      rw [hrep.apply (u * x ^ k * v), LinearRepresentation.eval_eq, map_mul, map_mul, map_pow,
        mul_apply_eq_comp, mul_apply_eq_comp]
      rfl
    rwa [← heq]
  exact ⟨u, x, v, hw_eq, hx1, infinite_pumped_inter hx1 hinf_L⟩

/-- Corollary of Theorem 5.5 (`cor:pump`, unnumbered): Let `α` be a finite alphabet, `S` an Artinian
semiring, and `L : α* → S` a recognizable weighted language. Then there exists `N ∈ ℕ` such that
every `w ∈ supp L` with `|w| ≥ N` admits a factorization `w = u x v` with `x ≠ ε` and
`{u x^k v | k ∈ ℕ} ∩ supp L` infinite. -/
theorem pumping_lemma_of_isArtinianSemiring {α : Type u} [Finite α] {S : Type v} [CommSemiring S]
    (hS : IsArtinianSemiring S) {L : FreeMonoid α → S} (hL : IsRecognizable L) :
    ∃ N : ℕ, ∀ w ∈ Function.support L, N ≤ wordLength w →
      ∃ u x v : FreeMonoid α, w = u * x * v ∧ x ≠ 1 ∧
        ({z : FreeMonoid α | ∃ k : ℕ, z = u * x ^ k * v} ∩ Function.support L).Infinite := by
  rw [isRecognizable_iff] at hL
  rcases hL with ⟨n, rep, hrep⟩
  have hfin : HasFiniteLength S (Fin n → S) := hS.hasFiniteLength_of_finite inferInstance
  exact pumping_lemma_of_hasFiniteLength rep hrep hfin

/-- Helper counting occurrences of a letter in a word in `FreeMonoid Bool`. -/
private def countLetter (b : Bool) (w : FreeMonoid Bool) : ℕ :=
  (FreeMonoid.toList w).count b

private theorem countLetter_mul (b : Bool) (u v : FreeMonoid Bool) :
    countLetter b (u * v) = countLetter b u + countLetter b v := by
  simp [countLetter, List.count_append]

private theorem countLetter_pow (b : Bool) (x : FreeMonoid Bool) (k : ℕ) :
    countLetter b (x ^ k) = k * countLetter b x := by
  induction k with
  | zero => simp [countLetter]
  | succ k ih =>
    rw [pow_succ, countLetter_mul, ih, Nat.succ_mul]

private theorem countLetter_anbn (b : Bool) (n : ℕ) :
    countLetter b (FreeMonoid.of false ^ n * FreeMonoid.of true ^ n) = n := by
  rw [countLetter_mul, countLetter_pow, countLetter_pow]
  cases b <;> simp [countLetter]

/-- Example 5.6: Over any Artinian semiring `S`, there is no recognizable weighted language
`L : {a, b}* → S` whose support is `{a^n b^n | n ∈ ℕ}`. -/
theorem not_isRecognizable_anbn {S : Type v} [CommSemiring S] (hS : IsArtinianSemiring S) :
    ¬ ∃ L : FreeMonoid Bool → S, IsRecognizable L ∧
        Function.support L =
          {w : FreeMonoid Bool |
            ∃ n : ℕ, w = FreeMonoid.of false ^ n * FreeMonoid.of true ^ n} := by
  rintro ⟨L, hrec, hsupp⟩
  obtain ⟨N, hN⟩ := pumping_lemma_of_isArtinianSemiring hS hrec
  let w : FreeMonoid Bool := FreeMonoid.of false ^ N * FreeMonoid.of true ^ N
  have hw_supp : w ∈ Function.support L := by
    rw [hsupp]
    exact ⟨N, rfl⟩
  have hw_len : N ≤ wordLength w := by
    simp only [w, wordLength_mul, wordLength_pow, wordLength_of, mul_one]
    omega
  obtain ⟨u, x, v, hw_eq, hx1, hinf⟩ := hN w hw_supp hw_len
  have hex_k : ∃ k : ℕ, 2 ≤ k ∧ u * x ^ k * v ∈ Function.support L := by
    have hdiff :
        (({z : FreeMonoid Bool | ∃ k : ℕ, z = u * x ^ k * v} ∩ Function.support L) \
          {u * x ^ 0 * v, u * x ^ 1 * v}).Nonempty :=
      (hinf.sdiff (Set.toFinite _)).nonempty
    rcases hdiff with ⟨z, ⟨⟨k, rfl⟩, hzL⟩, hznot⟩
    have hk0 : k ≠ 0 := fun h ↦ hznot (by simp [h])
    have hk1 : k ≠ 1 := fun h ↦ hznot (by simp [h])
    exact ⟨k, by omega, hzL⟩
  rcases hex_k with ⟨k, hk2, hkz⟩
  rw [hsupp] at hkz
  rcases hkz with ⟨m, hm⟩
  have hcf_w : countLetter false u + countLetter false x + countLetter false v = N := by
    have h1 := countLetter_anbn false N
    change countLetter false w = N at h1
    rw [hw_eq, countLetter_mul, countLetter_mul] at h1
    exact h1
  have hct_w : countLetter true u + countLetter true x + countLetter true v = N := by
    have h1 := countLetter_anbn true N
    change countLetter true w = N at h1
    rw [hw_eq, countLetter_mul, countLetter_mul] at h1
    exact h1
  have hcf_m : countLetter false u + k * countLetter false x + countLetter false v = m := by
    have h1 := congrArg (countLetter false) hm
    rw [countLetter_mul, countLetter_mul, countLetter_pow, countLetter_anbn] at h1
    exact h1
  have hct_m : countLetter true u + k * countLetter true x + countLetter true v = m := by
    have h1 := congrArg (countLetter true) hm
    rw [countLetter_mul, countLetter_mul, countLetter_pow, countLetter_anbn] at h1
    exact h1
  have hcx_eq : countLetter false x = countLetter true x := by
    have hdiff : (k - 1) * countLetter false x = (k - 1) * countLetter true x := by
      have h1 : countLetter false u + k * countLetter false x + countLetter false v =
          countLetter true u + k * countLetter true x + countLetter true v :=
        hcf_m.trans hct_m.symm
      have hk' : k = (k - 1) + 1 := by omega
      rw [hk', Nat.add_mul, one_mul, Nat.add_mul, one_mul] at h1
      omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) hdiff
  have hx_sum : countLetter false x + countLetter true x = wordLength x := by
    rw [wordLength_eq]
    simp only [countLetter]
    induction (FreeMonoid.toList x) with
    | nil => simp
    | cons c cs ih =>
      cases c
      · simp only [List.count_cons_self, List.count_cons_of_ne Bool.false_ne_true,
          List.length_cons]
        omega
      · simp only [List.count_cons_self, List.count_cons_of_ne Bool.false_ne_true.symm,
          List.length_cons]
        omega
  have hx_pos : 0 < wordLength x := wordLength_pos_iff.mpr hx1
  have hcf_pos : 0 < countLetter false x := by omega
  have hct_pos : 0 < countLetter true x := by omega
  have hmem_false : false ∈ FreeMonoid.toList x := List.count_pos_iff.mp hcf_pos
  have hmem_true : true ∈ FreeMonoid.toList x := List.count_pos_iff.mp hct_pos
  rcases List.append_of_mem hmem_true with ⟨l₁, l₂, hl⟩
  rcases List.append_of_mem hmem_false with ⟨r₁, r₂, hr⟩
  have hpow_ge2 : x ^ k = x * x * x ^ (k - 2) := by
    have hk' : k = 2 + (k - 2) := by omega
    conv_lhs => rw [hk', pow_add, sq]
  have hord : ∃ p q s : List Bool,
      FreeMonoid.toList (u * x ^ k * v) = p ++ true :: q ++ false :: s := by
    refine ⟨FreeMonoid.toList u ++ l₁, l₂ ++ r₁,
      r₂ ++ FreeMonoid.toList (x ^ (k - 2)) ++ FreeMonoid.toList v, ?_⟩
    rw [hpow_ge2]
    simp only [FreeMonoid.toList_mul]
    have hxx : FreeMonoid.toList x ++ FreeMonoid.toList x =
        l₁ ++ true :: (l₂ ++ r₁) ++ false :: r₂ := by
      calc
        FreeMonoid.toList x ++ FreeMonoid.toList x
          = (l₁ ++ true :: l₂) ++ (r₁ ++ false :: r₂) := congrArg₂ (· ++ ·) hl hr
        _ = l₁ ++ true :: (l₂ ++ r₁) ++ false :: r₂ := by simp [List.append_assoc]
    calc
      FreeMonoid.toList u ++ (FreeMonoid.toList x ++ FreeMonoid.toList x ++
          FreeMonoid.toList (x ^ (k - 2))) ++ FreeMonoid.toList v
        = FreeMonoid.toList u ++ ((l₁ ++ true :: (l₂ ++ r₁) ++ false :: r₂) ++
          FreeMonoid.toList (x ^ (k - 2))) ++ FreeMonoid.toList v := by rw [hxx]
      _ = (FreeMonoid.toList u ++ l₁) ++ true :: (l₂ ++ r₁) ++
          false :: (r₂ ++ FreeMonoid.toList (x ^ (k - 2)) ++ FreeMonoid.toList v) := by
        simp [List.append_assoc]
  rcases hord with ⟨p, q, s, hord_eq⟩
  have hrep_anbn : FreeMonoid.toList (FreeMonoid.of false ^ m * FreeMonoid.of true ^ m) =
      List.replicate m false ++ List.replicate m true := by
    have hpow_rep : ∀ (b : Bool) (n : ℕ),
        FreeMonoid.toList (FreeMonoid.of b ^ n) = List.replicate n b := by
      intro b n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ih, List.replicate_succ]
        rfl
    rw [FreeMonoid.toList_mul, hpow_rep, hpow_rep]
  rw [hm, hrep_anbn] at hord_eq
  have hp_lt : p.length < (List.replicate m false ++ List.replicate m true).length := by
    rw [hord_eq]; simp
  have hf_lt : p.length + 1 + q.length <
      (List.replicate m false ++ List.replicate m true).length := by
    rw [hord_eq]; simp; omega
  have hget_true : (List.replicate m false ++ List.replicate m true)[p.length]'hp_lt = true := by
    have h1 := congrArg (fun l : List Bool ↦ l[p.length]?) hord_eq
    have h2 : (p ++ true :: q ++ false :: s)[p.length]? = some true := by
      rw [List.append_assoc, List.getElem?_append_right (le_refl p.length), Nat.sub_self]
      rfl
    rw [List.getElem?_eq_getElem hp_lt, h2] at h1
    exact Option.some.inj h1
  have hget_false :
      (List.replicate m false ++ List.replicate m true)[p.length + 1 + q.length]'hf_lt = false := by
    have hidx : (p ++ true :: q ++ false :: s)[p.length + 1 + q.length]? = some false := by
      have hlen1 : p.length + 1 + q.length = (p ++ true :: q).length := by simp; omega
      rw [hlen1, List.getElem?_append_right (le_refl _), Nat.sub_self]
      rfl
    have h1 := congrArg (fun l : List Bool ↦ l[p.length + 1 + q.length]?) hord_eq
    rw [List.getElem?_eq_getElem hf_lt, hidx] at h1
    exact Option.some.inj h1
  have hp_ge_m : m ≤ p.length := by
    by_contra hlt
    have hpm : p.length < m := by omega
    rw [List.getElem_append_left (by simp [hpm]), List.getElem_replicate] at hget_true
    exact Bool.false_ne_true hget_true
  have hget_f_eq :
      (List.replicate m false ++ List.replicate m true)[p.length + 1 + q.length]'hf_lt = true := by
    rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
  exact Bool.false_ne_true (hget_false.symm.trans hget_f_eq)

end MainPumping

/-! ### Theorems 5.8 and 5.9: Infinite-alphabet pumping lemmata -/

section InfiniteAlphabet

/-- Theorem 5.8 (repaired with explicit `b ≠ 1`): Let `α` be a (possibly infinite) alphabet and
`L : α* → S` be a recognizable weighted language with linear representation `(Q, in, out, μ)`
such that `S^Q` has finite length `N = ℓ(S^Q)`. For any `a, b, c ∈ α*` with `b ≠ ε`, if
`a b^N c ∈ supp L`, then `{a b^k c | k ∈ ℕ} ∩ supp L` is infinite. -/
theorem pumping_lemma_pow_of_hasFiniteLength {α : Type u} {S : Type v} [CommSemiring S]
    {Q : Type w} [Finite Q] (rep : LinearRepresentation α S Q) {L : FreeMonoid α → S}
    (hrep : rep.Represents L) (hfin : HasFiniteLength S (Q → S))
    {a b c : FreeMonoid α} (hb : b ≠ 1)
    (hw : a * b ^ (semimoduleLength S (Q → S)).toNat * c ∈ Function.support L) :
    ({z : FreeMonoid α | ∃ k : ℕ, z = a * b ^ k * c} ∩ Function.support L).Infinite := by
  set N := (semimoduleLength S (Q → S)).toNat
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    have hlen0 : semimoduleLength S (Q → S) = 0 := by
      rw [← hfin.natCast_toNat, show (semimoduleLength S (Q → S)).toNat = 0 from hN0]; rfl
    have hsub : Subsingleton (Q → S) := semimoduleLength_eq_zero_iff.mp hlen0
    have hout0 : rep.output = 0 := Subsingleton.elim _ _
    have hL0 : L (a * b ^ N * c) = 0 := by
      rw [hrep.apply, LinearRepresentation.eval_eq, hout0, map_zero, map_zero]
    exact hw hL0
  have hpseudo : IsPseudoregular (rep.transition (b ^ N)) := by
    rw [map_pow]
    exact isPseudoregular_pow_semimoduleLength hfin (rep.transition b)
  have hDual : HasFiniteLength S (Module.Dual S (Q → S)) :=
    (hasFiniteLength_congr (piDualEquiv S Q)).mpr hfin
  let f : Module.Dual S (Q → S) := rep.input.comp (rep.transition a)
  let out' : Q → S := rep.transition c rep.output
  have h1 : f (rep.transition (b ^ N) out') ≠ 0 := by
    have heq : f (rep.transition (b ^ N) out') = L (a * b ^ N * c) := by
      rw [hrep.apply, LinearRepresentation.eval_eq, map_mul, map_mul,
        mul_apply_eq_comp, mul_apply_eq_comp]
      rfl
    rwa [heq]
  have hinf_m : {m : ℕ | f ((rep.transition (b ^ N) ^ m) out') ≠ 0}.Infinite :=
    pseudoregular_seq_infinite hDual hpseudo f out' h1
  have hbN_ne : b ^ N ≠ 1 := by
    apply wordLength_pos_iff.mp
    rw [wordLength_pow]
    exact Nat.mul_pos hN_pos (wordLength_pos_iff.mpr hb)
  have hinf_bN : {m : ℕ | a * (b ^ N) ^ m * c ∈ Function.support L}.Infinite := by
    refine hinf_m.mono fun m hm ↦ ?_
    change L (a * (b ^ N) ^ m * c) ≠ 0
    have heq : f ((rep.transition (b ^ N) ^ m) out') = L (a * (b ^ N) ^ m * c) := by
      rw [hrep.apply, LinearRepresentation.eval_eq, map_mul, map_mul,
        map_pow (f := rep.transition) (b ^ N) m, mul_apply_eq_comp, mul_apply_eq_comp]
      rfl
    rwa [← heq]
  have hinf_img := infinite_pumped_inter hbN_ne hinf_bN
  refine hinf_img.mono ?_
  rintro z ⟨⟨m, rfl⟩, hz⟩
  exact ⟨⟨N * m, by rw [pow_mul]⟩, hz⟩

/-- Single-letter specialization of Theorem 5.8: if `b ∈ α` is a single alphabet symbol and
`a · b^N · c ∈ supp L`, then `{a · b^k · c | k ∈ ℕ} ∩ supp L` is infinite. -/
theorem pumping_lemma_pow_of_hasFiniteLength_letter {α : Type u} {S : Type v} [CommSemiring S]
    {Q : Type w} [Finite Q] (rep : LinearRepresentation α S Q) {L : FreeMonoid α → S}
    (hrep : rep.Represents L) (hfin : HasFiniteLength S (Q → S))
    (a : FreeMonoid α) (b : α) (c : FreeMonoid α)
    (hw : a * FreeMonoid.of b ^ (semimoduleLength S (Q → S)).toNat * c ∈ Function.support L) :
    ({z : FreeMonoid α | ∃ k : ℕ, z = a * FreeMonoid.of b ^ k * c} ∩
      Function.support L).Infinite :=
  pumping_lemma_pow_of_hasFiniteLength rep hrep hfin
    (wordLength_pos_iff.mp (by simp)) hw

/-- Counterexample showing that the hypothesis `b ≠ 1` is necessary in Theorem 5.8 (`main.tex:1146`)
when `a, b, c ∈ α*`: for the constant-`1` recognizable weighted language over `ℚ` with 1 state
(`ℓ(ℚ^1) = 1`), taking `a = b = c = 1` satisfies `a * b^1 * c ∈ supp L` while
`{a * b^k * c | k ∈ ℕ} ∩ supp L = {1}` is finite. -/
theorem pumping_lemma_pow_counterexample_empty :
    ∃ (rep : LinearRepresentation Unit ℚ (Fin 1)) (L : FreeMonoid Unit → ℚ),
      rep.Represents L ∧ HasFiniteLength ℚ (Fin 1 → ℚ) ∧
      (1 : FreeMonoid Unit) * (1 : FreeMonoid Unit) ^ (semimoduleLength ℚ (Fin 1 → ℚ)).toNat * 1 ∈
        Function.support L ∧
      ({z : FreeMonoid Unit | ∃ k : ℕ, z = 1 * (1 : FreeMonoid Unit) ^ k * 1} ∩
        Function.support L).Finite := by
  let rep : LinearRepresentation Unit ℚ (Fin 1) :=
    { input := LinearMap.proj (0 : Fin 1)
      output := fun _ ↦ 1
      transition := 1 }
  refine ⟨rep, fun _ ↦ 1, ?_, hasFiniteLength_of_finiteDimensional ℚ (Fin 1 → ℚ), ?_, ?_⟩
  · rw [LinearRepresentation.represents_iff]
    intro w
    rw [LinearRepresentation.eval_eq]
    simp [rep]
  · exact one_ne_zero
  · refine (Set.finite_singleton (1 : FreeMonoid Unit)).subset ?_
    rintro z ⟨⟨k, rfl⟩, _⟩
    simp

/-- Theorem 5.9 (linear-representation form): Let `S` be a finite commutative semiring, `α` a
(possibly infinite) alphabet, and `(Q, in, out, μ)` a linear representation of `L : α* → S`.
Then there exists `N ∈ ℕ` such that every `w ∈ supp L` with `|w| ≥ N` admits a factorization
`w = u x v` with `x ≠ ε` and `{u x^k v | k ∈ ℕ} ∩ supp L` infinite. -/
theorem pumping_lemma_of_finite_semiring_rep {α : Type u} {S : Type v} [CommSemiring S] [Finite S]
    {Q : Type w} [Finite Q] (rep : LinearRepresentation α S Q) {L : FreeMonoid α → S}
    (hrep : rep.Represents L) :
    ∃ N : ℕ, ∀ w ∈ Function.support L, N ≤ wordLength w →
      ∃ u x v : FreeMonoid α, w = u * x * v ∧ x ≠ 1 ∧
        ({z : FreeMonoid α | ∃ k : ℕ, z = u * x ^ k * v} ∩ Function.support L).Infinite := by
  classical
  have : Finite (Module.End S (Q → S)) :=
    Finite.of_injective (fun f : Module.End S (Q → S) ↦ (f : (Q → S) → (Q → S)))
      DFunLike.coe_injective
  let φ : α → Module.End S (Q → S) := fun a ↦ rep.transition (FreeMonoid.of a)
  let Γ := Set.range φ
  have : Finite Γ := inferInstance
  let toΓ : α → Γ := fun a ↦ ⟨φ a, ⟨a, rfl⟩⟩
  let ψ : FreeMonoid α →* FreeMonoid Γ := FreeMonoid.lift fun a ↦ FreeMonoid.of (toΓ a)
  let μ' : FreeMonoid Γ →* Module.End S (Q → S) := FreeMonoid.lift Subtype.val
  have hμ_eq : ∀ w : FreeMonoid α, μ' (ψ w) = rep.transition w := by
    have hhom : μ'.comp ψ = rep.transition := by
      apply FreeMonoid.hom_eq
      intro a
      simp [μ', ψ, toΓ, φ]
    intro w
    exact DFunLike.congr_fun hhom w
  have hψ_toList : ∀ w : FreeMonoid α,
      FreeMonoid.toList (ψ w) = (FreeMonoid.toList w).map toΓ := by
    intro w
    have hlist : ∀ l : List α,
        FreeMonoid.toList (ψ (FreeMonoid.ofList l)) = l.map toΓ := by
      intro l
      induction l with
      | nil => simp [ψ]
      | cons a l ih =>
        have hmul : FreeMonoid.ofList (a :: l) = FreeMonoid.of a * FreeMonoid.ofList l := rfl
        rw [hmul, map_mul, FreeMonoid.toList_mul, ih]
        simp [ψ]
    have hw : w = FreeMonoid.ofList (FreeMonoid.toList w) := (FreeMonoid.ofList_toList w).symm
    conv_lhs => rw [hw]
    exact hlist (FreeMonoid.toList w)
  have hψ_len : ∀ w : FreeMonoid α, wordLength (ψ w) = wordLength w := by
    intro w
    rw [wordLength_eq, wordLength_eq, hψ_toList, List.length_map]
  let rep' : LinearRepresentation Γ S Q :=
    { input := rep.input
      output := rep.output
      transition := μ' }
  let L' : FreeMonoid Γ → S := rep'.eval
  have hL_eq : ∀ w : FreeMonoid α, L' (ψ w) = L w := by
    intro w
    dsimp only [L']
    rw [LinearRepresentation.eval_eq, hrep.apply w, LinearRepresentation.eval_eq]
    exact congrArg rep.input (congrArg (fun g : Module.End S (Q → S) ↦ g rep.output) (hμ_eq w))
  have hfinQ : HasFiniteLength S (Q → S) := hasFiniteLength_of_finite
  obtain ⟨N, hN⟩ := pumping_lemma_of_hasFiniteLength rep' rep'.represents_self hfinQ
  refine ⟨N, fun w hw hlen ↦ ?_⟩
  have hψw_supp : ψ w ∈ Function.support L' := by
    change L' (ψ w) ≠ 0
    rw [hL_eq w]
    exact hw
  have hψw_len : N ≤ wordLength (ψ w) := by rwa [hψ_len]
  obtain ⟨u', x', v', hsplit', hx'1, hinf'⟩ := hN (ψ w) hψw_supp hψw_len
  let lu := wordLength u'
  let lx := wordLength x'
  let u : FreeMonoid α := FreeMonoid.ofList ((FreeMonoid.toList w).take lu)
  let x : FreeMonoid α := FreeMonoid.ofList (((FreeMonoid.toList w).drop lu).take lx)
  let v : FreeMonoid α := FreeMonoid.ofList ((FreeMonoid.toList w).drop (lu + lx))
  have hw_split : w = u * x * v := by
    apply freeMonoid_ext_toList
    simp only [u, x, v, FreeMonoid.toList_mul]
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hψu : ψ u = u' := by
    apply freeMonoid_ext_toList
    rw [hψ_toList, FreeMonoid.toList_ofList, List.map_take, ← hψ_toList, hsplit',
      FreeMonoid.toList_mul, FreeMonoid.toList_mul, List.append_assoc]
    have hlu : (FreeMonoid.toList u').length = lu := (wordLength_eq u').symm
    rw [← hlu, List.take_left]
  have hψx : ψ x = x' := by
    apply freeMonoid_ext_toList
    rw [hψ_toList, FreeMonoid.toList_ofList, List.map_take, List.map_drop, ← hψ_toList,
      hsplit', FreeMonoid.toList_mul, FreeMonoid.toList_mul, List.append_assoc]
    have hlu : (FreeMonoid.toList u').length = lu := (wordLength_eq u').symm
    have hlx : (FreeMonoid.toList x').length = lx := (wordLength_eq x').symm
    rw [← hlu, List.drop_left, ← hlx, List.take_left]
  have hψv : ψ v = v' := by
    apply freeMonoid_ext_toList
    rw [hψ_toList, FreeMonoid.toList_ofList, List.map_drop, ← hψ_toList, hsplit',
      FreeMonoid.toList_mul, FreeMonoid.toList_mul]
    have haux : (FreeMonoid.toList u' ++ FreeMonoid.toList x').length = lu + lx := by
      rw [List.length_append, ← wordLength_eq, ← wordLength_eq]
    rw [← haux, List.drop_left]
  have hx1 : x ≠ 1 := by
    apply wordLength_pos_iff.mp
    rw [← hψ_len x, hψx]
    exact wordLength_pos_iff.mpr hx'1
  have hinf_k : {k : ℕ | u' * x' ^ k * v' ∈ Function.support L'}.Infinite := by
    by_contra hfin_k
    rw [Set.not_infinite] at hfin_k
    have hsub : {z : FreeMonoid Γ | ∃ k : ℕ, z = u' * x' ^ k * v'} ∩ Function.support L' ⊆
        (fun k : ℕ ↦ u' * x' ^ k * v') '' {k : ℕ | u' * x' ^ k * v' ∈ Function.support L'} := by
      rintro z ⟨⟨k, rfl⟩, hz⟩
      exact ⟨k, hz, rfl⟩
    exact hinf' ((hfin_k.image _).subset hsub)
  have hinf_L : {k : ℕ | u * x ^ k * v ∈ Function.support L}.Infinite := by
    refine hinf_k.mono fun k hk ↦ ?_
    change L (u * x ^ k * v) ≠ 0
    rw [← hL_eq (u * x ^ k * v), map_mul, map_mul, map_pow, hψu, hψx, hψv]
    exact hk
  exact ⟨u, x, v, hw_split, hx1, infinite_pumped_inter hx1 hinf_L⟩

/-- Theorem 5.9 (`IsRecognizable` form): For any finite commutative semiring `S`, any (possibly
infinite) alphabet `α`, and any recognizable weighted language `L : α* → S`, there exists `N ∈ ℕ`
such that every `w ∈ supp L` with `|w| ≥ N` admits `w = u x v` with `x ≠ ε` and
`{u x^k v | k ∈ ℕ} ∩ supp L` infinite. -/
theorem pumping_lemma_of_finite_semiring {α : Type u} {S : Type v} [CommSemiring S] [Finite S]
    {L : FreeMonoid α → S} (hL : IsRecognizable L) :
    ∃ N : ℕ, ∀ w ∈ Function.support L, N ≤ wordLength w →
      ∃ u x v : FreeMonoid α, w = u * x * v ∧ x ≠ 1 ∧
        ({z : FreeMonoid α | ∃ k : ℕ, z = u * x ^ k * v} ∩ Function.support L).Infinite := by
  rw [isRecognizable_iff] at hL
  rcases hL with ⟨n, rep, hrep⟩
  exact pumping_lemma_of_finite_semiring_rep rep hrep

end InfiniteAlphabet

/-! ### Non-degenerate intended-domain joint-hypothesis witness -/

section Witness

/-- Non-degenerate intended-domain witness for the Corollary of Theorem 5.5 and Theorem 5.5 over
the infinite non-field, non-zero-sum-free Artinian ring `DualNumber ℚ` (`ℚ[x]/(x^2)`): the 2-state
recognizable weighted language `L(w) = 1 + (#true in w) · ε` over `Bool` satisfies all hypotheses
of the Corollary of Theorem 5.5 and takes infinitely many distinct nonzero values. -/
theorem dualNumber_rat_pumping_witness :
    ∃ L : FreeMonoid Bool → DualNumber ℚ,
      IsArtinianSemiring (DualNumber ℚ) ∧
      IsRecognizable L ∧
      (∀ w : FreeMonoid Bool,
        L w = 1 + ((FreeMonoid.toList w).count true : DualNumber ℚ) * DualNumber.eps) ∧
      (∀ w : FreeMonoid Bool, w ∈ Function.support L) := by
  let stepA : Module.End (DualNumber ℚ) (Fin 2 → DualNumber ℚ) := 1
  let stepB : Module.End (DualNumber ℚ) (Fin 2 → DualNumber ℚ) :=
    { toFun := fun v ↦ ![v 0 + DualNumber.eps * v 1, v 1]
      map_add' := fun v w ↦ by
        funext i; fin_cases i
        · change (v 0 + w 0) + DualNumber.eps * (v 1 + w 1) =
            (v 0 + DualNumber.eps * v 1) + (w 0 + DualNumber.eps * w 1)
          ring
        · rfl
      map_smul' := fun r v ↦ by
        funext i; fin_cases i
        · change r * v 0 + DualNumber.eps * (r * v 1) = r * (v 0 + DualNumber.eps * v 1)
          ring
        · rfl }
  let rep : LinearRepresentation Bool (DualNumber ℚ) (Fin 2) :=
    { input := LinearMap.proj (0 : Fin 2)
      output := ![1, 1]
      transition := FreeMonoid.lift fun b ↦ if b then stepB else stepA }
  have htrans_list : ∀ l : List Bool,
      rep.transition (FreeMonoid.ofList l) rep.output =
        ![1 + (l.count true : DualNumber ℚ) * DualNumber.eps, 1] := by
    intro l
    induction l with
    | nil =>
      funext i; fin_cases i <;> simp [rep]
    | cons b l ih =>
      have hmul : FreeMonoid.ofList (b :: l) = FreeMonoid.of b * FreeMonoid.ofList l := rfl
      rw [hmul, map_mul, mul_apply_eq_comp, ih]
      cases b
      · have hA : rep.transition (FreeMonoid.of false) = stepA := by simp [rep]
        rw [hA]
        funext i; fin_cases i <;> simp [stepA]
      · have hB : rep.transition (FreeMonoid.of true) = stepB := by simp [rep]
        rw [hB]
        funext i; fin_cases i
        · change (1 + (l.count true : DualNumber ℚ) * DualNumber.eps) + DualNumber.eps * 1 =
            1 + ((List.count true (true :: l) : ℕ) : DualNumber ℚ) * DualNumber.eps
          simp only [List.count_cons_self, Nat.cast_add, Nat.cast_one]
          ring
        · rfl
  have htrans : ∀ w : FreeMonoid Bool,
      rep.transition w rep.output =
        ![1 + ((FreeMonoid.toList w).count true : DualNumber ℚ) * DualNumber.eps, 1] := by
    intro w
    have hw : w = FreeMonoid.ofList (FreeMonoid.toList w) := (FreeMonoid.ofList_toList w).symm
    conv_lhs => rw [hw]
    exact htrans_list (FreeMonoid.toList w)
  refine ⟨rep.eval, isArtinianSemiring_dualNumber_rat,
    (isRecognizable_iff rep.eval).mpr ⟨2, rep, rep.represents_self⟩, ?_, ?_⟩
  · intro w
    rw [LinearRepresentation.eval_eq, htrans w]
    simp [rep]
  · intro w hw
    change rep.eval w = 0 at hw
    rw [LinearRepresentation.eval_eq, htrans w] at hw
    have h0 : 1 + ((FreeMonoid.toList w).count true : DualNumber ℚ) * DualNumber.eps = 0 := by
      simpa [rep] using hw
    have hfst := congrArg TrivSqZeroExt.fst h0
    rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one, TrivSqZeroExt.fst_mul, DualNumber.fst_eps,
      mul_zero, add_zero, TrivSqZeroExt.fst_zero] at hfst
    exact one_ne_zero hfst

end Witness

end Papers.arxiv_2309_02758

end
