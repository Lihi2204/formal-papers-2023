module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Permutation Patterns
   of the Iterated Syracuse Function", arXiv:2308.00644, https://arxiv.org/abs/2308.00644v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00644.TriplesFive
public import Papers.arxiv_2308_00644.Quadruples

import Mathlib.Tactic.FinCases

/-!
# Syracuse Dropping Time and Density Limits for $k = 1, 2, 3$

Formalizes Section 6 of Melvyn B. Nathanson, *Permutation Patterns of the Iterated Syracuse
Function* (`arXiv:2308.00644`, Integers 24A (2024), #A14, pp. 1–24):

1. General characterization of `(k : ℕ∞) < droppingTime m` via initial permutation patterns
   `(1, a_2, ..., a_{k+1})` starting with `1` (`StartsWithOnePattern`, `HasInitialStartsWithOne`),
   together with refutation counterexamples (`m = 9` and `m = 7` at `k = 1`) for the extraneous
   `"not"` in the prose characterization of Section 6, and the repaired distinctness equivalence.
2. Unconditional permutation-pattern characterizations of `droppingTime m ≤ k` for `k = 1, 2, 3`
   derived from the nonexistence of odd nontrivial 1-, 2-, and 3-cycles.
3. Exact relative densities and asymptotic limits (`1 / 2`, `5 / 8`, `3 / 4`) for `droppingCount k`
   over both `M : ℕ` and `x : ℝ` (`theorem_dropping_time`, `theorem_dropping_time_real`).

Every declaration lives inside `namespace Papers.arxiv_2308_00644` and is proved under standard
Lean axioms.

## Main declarations

- `droppingTime_one_eq_top`, `droppingCount_eq_countingFn_odd`, `StartsWithOnePattern`,
  `HasInitialStartsWithOne`, `hasInitialStartsWithOne_iff`,
  `coe_lt_droppingTime_of_hasInitialStartsWithOne`,
  `coe_lt_droppingTime_and_inj_iff_hasInitialStartsWithOne`.
- `erratum_sec6_droppingTime_counterexample_nine`,
  `erratum_sec6_droppingTime_counterexample_seven`, `erratum_sec6_prose_counterexamples`,
  `erratum_sec6_prose_not_iff`.
- `startsWithOnePattern_one_iff`, `startsWithOnePattern_two_iff`,
  `startsWithOnePattern_three_iff`, `injective_syracuseTuple_of_coe_lt_droppingTime_le_three`,
  `coe_lt_droppingTime_iff_hasInitialStartsWithOne_of_le_three`,
  `one_lt_droppingTime_iff`..`droppingTime_le_three_iff`.
- `sixStartsWithOneQuads`, `six_startsWithOne_quad_density`, `droppingTime_le_one_density`,
  `droppingTime_le_two_density`, `droppingTime_le_three_density`,
  `tendsto_countingFn_floor_div_half`, `theorem_dropping_time`,
  `droppingCount_eq_card_real_le`, `theorem_dropping_time_real`.

## Source correspondence

- `main.tex` Section 6: dropping time characterization,
  discrepancy analysis, and the dropping-time density theorem.

## Formalization notes

- The Section 6 prose (`main.tex:1433–1437`, `arXiv:2308.00644v1`) states `D(m) > k` iff
  `S^i(m) ≠ 1` (`1 ≤ i ≤ k`) and `(m, ..., S^k(m))` does *not* have pattern
  `(1, a_2, ..., a_{k+1})`.
  Both directions fail as written (witnessed at `m = 9, k = 1` and `m = 7, k = 1` in
  `erratum_sec6_droppingTime_counterexample_nine`,
  `erratum_sec6_droppingTime_counterexample_seven`, `erratum_sec6_prose_counterexamples`, and
  `erratum_sec6_prose_not_iff`). Removing `"not"` and assuming distinctness
  (`Function.Injective (syracuseTuple (k + 1) m)`) yields the exact general equivalence
  (`coe_lt_droppingTime_and_inj_iff_hasInitialStartsWithOne`), with injectivity holding
  automatically for `k ≤ 3` by nonexistence of short odd cycles.
-/

public section

open Filter
open scoped Topology symmDiff

namespace Papers.arxiv_2308_00644

/-! ### 1. Base Properties and Patterns Starting with 1 -/

/-- The dropping time of `1` is `⊤`, since `Nat.collatzSyracuseStep^[n] 1 = 1` for all `n`. -/
@[simp]
theorem droppingTime_one_eq_top : droppingTime 1 = ⊤ := by
  rw [droppingTime_def, eq_top_iff]
  refine le_sInf fun x hx ↦ ?_
  rcases hx with ⟨n, _, rfl, hlt⟩
  rw [Nat.collatzSyracuseStep_iterate_one] at hlt
  omega

/-- Including or excluding `m = 1` leaves `droppingCount k M` unchanged. -/
theorem droppingCount_eq_countingFn_odd (k M : ℕ) :
    droppingCount k M = countingFn {m : ℕ | Odd m ∧ droppingTime m ≤ (k : ℕ∞)} M := by
  rw [droppingCount_def]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨hm, _, hle⟩ ↦ ⟨hm, hle⟩, fun ⟨hm, hle⟩ ↦ ⟨hm, ?_, hle⟩⟩
  have hm0 : 0 < m := pos_of_mem_omegaSet (mem_omegaSet.mpr hm)
  by_contra hle1
  have hm1 : m = 1 := by omega
  subst hm1
  rw [droppingTime_one_eq_top] at hle
  exact absurd hle (not_le_of_gt (ENat.natCast_lt_top k))

/-- A permutation pattern `σ` starts with `1` (representing `(1, a_2, ..., a_{k+1})`) when it
has length `k + 1` and places rank `0` at position `0`. -/
def StartsWithOnePattern (k : ℕ) (σ : PatternPerm) : Prop :=
  σ.size = k + 1 ∧ (σ.perm ⟨0, σ.size_pos⟩).val = 0

/-- Definitional unfolding of `StartsWithOnePattern`. -/
lemma startsWithOnePattern_def (k : ℕ) (σ : PatternPerm) :
    StartsWithOnePattern k σ = (σ.size = k + 1 ∧ (σ.perm ⟨0, σ.size_pos⟩).val = 0) := by rfl

/-- An odd integer `m` has an initial Syracuse pattern starting with `1` of length `k + 1` when
its `(k + 1)`-tuple has distinct coordinates and permutation pattern `(1, a_2, ..., a_{k+1})`. -/
def HasInitialStartsWithOne (k m : ℕ) : Prop :=
  ∃ σ : PatternPerm, StartsWithOnePattern k σ ∧ HasSyracusePattern σ m

/-- Definitional unfolding of `HasInitialStartsWithOne`. -/
lemma hasInitialStartsWithOne_def (k m : ℕ) :
    HasInitialStartsWithOne k m =
      (∃ σ : PatternPerm, StartsWithOnePattern k σ ∧ HasSyracusePattern σ m) := by rfl

private lemma hasSyracusePattern_ofTuple {n : ℕ} (hn : 0 < n) {m : ℕ} (hm : Odd m)
    (hinj : Function.Injective (syracuseTuple n m)) :
    HasSyracusePattern (PatternPerm.ofTuple hn (syracuseTuple n m) hinj) m := by
  rw [hasSyracusePattern_def]
  exact ⟨hm, hinj, rfl⟩

/-- Explicit characterization of `HasInitialStartsWithOne k m` via orbit distinctness and
strict dominance `m < S^i(m)` for `1 ≤ i ≤ k`. -/
theorem hasInitialStartsWithOne_iff {k m : ℕ} :
    HasInitialStartsWithOne k m ↔
      Odd m ∧ Function.Injective (syracuseTuple (k + 1) m) ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ k → m < Nat.collatzSyracuseStep^[i] m := by
  constructor
  · rintro ⟨σ, ⟨hsz, h0⟩, hpat⟩
    rw [hasSyracusePattern_iff_isOrderIsomorphic] at hpat
    rcases hpat with ⟨hm_odd, hinj, hiso⟩
    refine ⟨hm_odd, ?_, ?_⟩
    · intro i j hij
      have hij' : syracuseTuple σ.size m (i.cast hsz.symm) =
          syracuseTuple σ.size m (j.cast hsz.symm) := by
        simpa using hij
      exact Fin.ext (by simpa using congrArg Fin.val (hinj hij'))
    · intro i hi1 hik
      let z : Fin σ.size := ⟨0, σ.size_pos⟩
      let idx : Fin σ.size := ⟨i, by omega⟩
      have hne : z ≠ idx := fun h ↦ by
        have := congrArg Fin.val h
        dsimp only [z, idx] at this
        omega
      have hpne : σ.perm z ≠ σ.perm idx := fun h ↦ hne (σ.perm.injective h)
      have hplt : σ.perm z < σ.perm idx := by
        rw [Fin.lt_def, h0]
        exact Nat.pos_of_ne_zero fun hz ↦ hpne (Fin.ext (by rw [h0, hz]))
      have ht := (hiso z idx).mpr hplt
      simpa [z, idx, syracuseTuple_apply] using ht
  · rintro ⟨hm_odd, hinj, hgt⟩
    let p := PatternPerm.ofTuple (Nat.succ_pos k) (syracuseTuple (k + 1) m) hinj
    refine ⟨p, ⟨rfl, ?_⟩, hasSyracusePattern_ofTuple (Nat.succ_pos k) hm_odd hinj⟩
    have hiso := PatternPerm.isOrderIsomorphic_ofTuple (Nat.succ_pos k) (syracuseTuple (k + 1) m)
      hinj
    change (p.perm ⟨0, Nat.succ_pos k⟩).val = 0
    by_contra hne0
    let u : Fin (k + 1) := p.perm.symm ⟨0, Nat.succ_pos k⟩
    have hu0 : u ≠ ⟨0, Nat.succ_pos k⟩ := by
      intro hu
      apply hne0
      have hperm : p.perm u = ⟨0, Nat.succ_pos k⟩ := p.perm.apply_symm_apply _
      rw [hu] at hperm
      exact congrArg Fin.val hperm
    have hu_pos : 1 ≤ u.val := Nat.pos_of_ne_zero fun hz ↦ hu0 (Fin.ext hz)
    have hlt : syracuseTuple (k + 1) m ⟨0, Nat.succ_pos k⟩ < syracuseTuple (k + 1) m u := by
      simpa [syracuseTuple_apply] using hgt u.val hu_pos (Nat.lt_succ_iff.mp u.isLt)
    have hplt : (p.perm ⟨0, Nat.succ_pos k⟩).val < (p.perm u).val :=
      Fin.lt_def.mp ((hiso ⟨0, Nat.succ_pos k⟩ u).mpr hlt)
    have hval0 : (p.perm u).val = 0 := congrArg Fin.val (p.perm.apply_symm_apply _)
    rw [hval0] at hplt
    omega

/-- Soundness of `(1, a_2, ..., a_{k+1})`: if `1 < m` and `(m, ..., S^k(m))` has an initial
pattern starting with `1`, then `D(m) > k` and `S^i(m) ≠ 1` for all `1 ≤ i ≤ k`. -/
theorem coe_lt_droppingTime_of_hasInitialStartsWithOne {k m : ℕ} (hm1 : 1 < m)
    (h : HasInitialStartsWithOne k m) :
    (k : ℕ∞) < droppingTime m ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ k → Nat.collatzSyracuseStep^[i] m ≠ 1) := by
  rcases hasInitialStartsWithOne_iff.mp h with ⟨_, _, hgt⟩
  refine ⟨(coe_lt_droppingTime_iff m k).mpr fun n hn1 hnk ↦ (hgt n hn1 hnk).le,
    fun i hi1 hik h1 ↦ ?_⟩
  have h1lt : 1 < Nat.collatzSyracuseStep^[i] m := hm1.trans (hgt i hi1 hik)
  omega

/-- General characterization for every odd `m` and `k : ℕ`: `D(m) > k` together with
distinctness of `(m, S(m), ..., S^k(m))` holds iff `HasInitialStartsWithOne k m`. -/
theorem coe_lt_droppingTime_and_inj_iff_hasInitialStartsWithOne {k m : ℕ}
    (hm : Odd m) :
    ((k : ℕ∞) < droppingTime m ∧ Function.Injective (syracuseTuple (k + 1) m)) ↔
      HasInitialStartsWithOne k m := by
  rw [hasInitialStartsWithOne_iff, coe_lt_droppingTime_iff]
  constructor
  · rintro ⟨hle, hinj⟩
    refine ⟨hm, hinj, fun i hi1 hik ↦ ?_⟩
    have hle_i := hle i hi1 hik
    have hne_i : Nat.collatzSyracuseStep^[i] m ≠ m := by
      intro heq
      have h0i : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = ⟨i, by omega⟩ :=
        hinj (by simpa [syracuseTuple_apply] using heq.symm)
      have := congrArg Fin.val h0i
      simp at this
      omega
    omega
  · rintro ⟨_, hinj, hgt⟩
    exact ⟨fun n hn1 hnk ↦ (hgt n hn1 hnk).le, hinj⟩

/-! ### 2. Refutation Counterexamples for Section 6 Prose Characterization -/

/-- Counterexample `m = 9, k = 1` falsifying the backward implication of the negated
dropping-time characterization: `Odd 9`, `1 < 9`, `D(9) ≤ 1` (since `S(9) = 7 < 9`), yet
`S(9) ≠ 1` and `(9, S(9))` has pattern `(2, 1)`, not `(1, 2)`. -/
theorem erratum_sec6_droppingTime_counterexample_nine :
    Odd 9 ∧ 1 < 9 ∧ droppingTime 9 ≤ (1 : ℕ∞) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ 1 → Nat.collatzSyracuseStep^[i] 9 ≠ 1) ∧
      ¬ HasInitialStartsWithOne 1 9 := by
  have hs9 : Nat.collatzSyracuseStep 9 = 7 := by
    simpa using collatzSyracuseStep_of_mod_sixteen_eq_nine 0
  have hle : droppingTime 9 ≤ (1 : ℕ∞) :=
    (droppingTime_le_coe_iff 9 1).mpr ⟨1, le_rfl, le_rfl, by simp [hs9]⟩
  refine ⟨by decide, by decide, hle, fun i hi1 hik ↦ ?_, fun h ↦ ?_⟩
  · have : i = 1 := by omega
    subst this
    simp [hs9]
  · have hgt := (coe_lt_droppingTime_of_hasInitialStartsWithOne (by decide) h).1
    exact absurd hle (not_le_of_gt hgt)

/-- Counterexample `m = 7, k = 1` falsifying the forward implication of the negated
dropping-time characterization: `Odd 7`, `1 < 7`, `D(7) > 1` (since `S(7) = 11 > 7`), yet
`(7, S(7))` does have pattern `(1, 2)`. -/
theorem erratum_sec6_droppingTime_counterexample_seven :
    Odd 7 ∧ 1 < 7 ∧ (1 : ℕ∞) < droppingTime 7 ∧ HasInitialStartsWithOne 1 7 := by
  have hs7 : Nat.collatzSyracuseStep 7 = 11 := by
    simpa using collatzSyracuseStep_of_mod_eight_eq_seven 0
  have hgt : (1 : ℕ∞) < droppingTime 7 :=
    (coe_lt_droppingTime_iff 7 1).mpr fun n hn1 hn ↦ by
      have : n = 1 := by omega
      subst this
      simp [hs7]
  refine ⟨by decide, by decide, hgt, PatternPerm.perm12, ⟨rfl, rfl⟩, ?_⟩
  exact hasSyracusePattern_perm12_of_mod_four_eq_three (m := 7) (by decide)

/-- Direct negation of the literal `"is not of the form (1, a_2, ..., a_{k+1})"` equivalence at
both `m = 9, k = 1` and `m = 7, k = 1`. -/
theorem erratum_sec6_prose_counterexamples :
    ¬ ((1 : ℕ∞) < droppingTime 9 ↔
        (∀ i ∈ Finset.Icc 1 1, Nat.collatzSyracuseStep^[i] 9 ≠ 1) ∧
          ¬ HasInitialStartsWithOne 1 9) ∧
    ¬ ((1 : ℕ∞) < droppingTime 7 ↔
        (∀ i ∈ Finset.Icc 1 1, Nat.collatzSyracuseStep^[i] 7 ≠ 1) ∧
          ¬ HasInitialStartsWithOne 1 7) := by
  refine ⟨fun hiff ↦ ?_, fun hiff ↦ ?_⟩
  · rcases erratum_sec6_droppingTime_counterexample_nine with ⟨_, _, hle, hne1, hnot⟩
    have hgt := hiff.mpr ⟨fun i hi ↦ hne1 i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2, hnot⟩
    exact absurd hle (not_le_of_gt hgt)
  · rcases erratum_sec6_droppingTime_counterexample_seven with ⟨_, _, hgt, hinit⟩
    exact (hiff.mp hgt).2 hinit

/-- Direct universal negation of the literal `"is not of the form (1, a_2, ..., a_{k+1})"`
dropping-time equivalence in Section 6 (`main.tex:1433-1437`). -/
theorem erratum_sec6_prose_not_iff :
    ¬ (∀ k m : ℕ, 1 ≤ k → Odd m → 1 < m →
      ((k : ℕ∞) < droppingTime m ↔
        (∀ i ∈ Finset.Icc 1 k, Nat.collatzSyracuseStep^[i] m ≠ 1) ∧
          ¬ HasInitialStartsWithOne k m)) := by
  intro h
  exact erratum_sec6_prose_counterexamples.1 (h 1 9 le_rfl (by decide) (by decide))

/-! ### 3. Exact Pattern Enumerations and Short-Cycle Distinctness for `k = 1, 2, 3` -/

/-- Exact enumeration of `StartsWithOnePattern 1`: only `(1, 2)`. -/
theorem startsWithOnePattern_one_iff (σ : PatternPerm) :
    StartsWithOnePattern 1 σ ↔ σ = PatternPerm.perm12 := by
  constructor
  · rintro ⟨hsz, h0⟩
    have hsz' : σ.size = PatternPerm.perm12.size := hsz
    refine PatternPerm.eq_of_size_eq hsz' fun i ↦ ?_
    rcases i with ⟨v, hv⟩
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
    · have h12 : (PatternPerm.perm12.perm ((⟨0, hv⟩ : Fin σ.size).cast hsz')).val = 0 := by
        have hcast :
            Fin.cast hsz' (⟨0, hv⟩ : Fin σ.size) =
              (⟨0, PatternPerm.perm12.size_pos⟩ : Fin PatternPerm.perm12.size) :=
          Fin.ext rfl
        rw [hcast]
        decide
      exact h0.trans h12.symm
    · have hne : σ.perm ⟨1, hv⟩ ≠ σ.perm ⟨0, σ.size_pos⟩ := fun h ↦ by
        have hv10 := congrArg Fin.val (σ.perm.injective h)
        dsimp at hv10
        omega
      have hlt : (σ.perm ⟨1, hv⟩).val < 2 := by
        have := (σ.perm ⟨1, hv⟩).isLt
        omega
      have hne0 : (σ.perm ⟨1, hv⟩).val ≠ 0 := fun h ↦ hne (Fin.ext (h.trans h0.symm))
      have hval1 : (σ.perm ⟨1, hv⟩).val = 1 := by omega
      have h12 : (PatternPerm.perm12.perm ((⟨1, hv⟩ : Fin σ.size).cast hsz')).val = 1 := by
        have hcast :
            Fin.cast hsz' (⟨1, hv⟩ : Fin σ.size) =
              (⟨1, by decide⟩ : Fin PatternPerm.perm12.size) :=
          Fin.ext rfl
        rw [hcast]
        decide
      exact hval1.trans h12.symm
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- Exact enumeration of `StartsWithOnePattern 2`: `(1, 2, 3)` and `(1, 3, 2)`. -/
theorem startsWithOnePattern_two_iff (σ : PatternPerm) :
    StartsWithOnePattern 2 σ ↔ σ = PatternPerm.perm123 ∨ σ = PatternPerm.perm132 := by
  constructor
  · rintro ⟨hsz, h0⟩
    rcases PatternPerm.eq_of_size_eq_three hsz with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp_all +decide
    · simp_all +decide
    · simp_all +decide
    · simp_all +decide
  · rintro (rfl | rfl) <;> exact ⟨rfl, by decide⟩

private lemma eq_perm4_of_vals {σ π : PatternPerm} (hsz : σ.size = 4) (hszπ : π.size = 4)
    {a₀ a₁ a₂ a₃ : ℕ}
    (hs0 : (σ.perm ⟨0, by omega⟩).val = a₀) (hs1 : (σ.perm ⟨1, by omega⟩).val = a₁)
    (hs2 : (σ.perm ⟨2, by omega⟩).val = a₂) (hs3 : (σ.perm ⟨3, by omega⟩).val = a₃)
    (hpi : ∀ i : Fin 4, (π.perm (i.cast hszπ.symm)).val = ([a₀, a₁, a₂, a₃] : List ℕ)[i.val]) :
    σ = π :=
  PatternPerm.eq_of_size_eq (hsz.trans hszπ.symm) fun i ↦ by
    rcases i with ⟨v, hv⟩
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) with rfl | rfl | rfl | rfl
    · have e1 : (⟨0, hv⟩ : Fin σ.size) = ⟨0, by omega⟩ := Fin.ext rfl
      have e2 : (⟨0, hv⟩ : Fin σ.size).cast (hsz.trans hszπ.symm) =
          (0 : Fin 4).cast hszπ.symm := Fin.ext rfl
      rw [e1, e2, hs0]; simpa using (hpi 0).symm
    · have e1 : (⟨1, hv⟩ : Fin σ.size) = ⟨1, by omega⟩ := Fin.ext rfl
      have e2 : (⟨1, hv⟩ : Fin σ.size).cast (hsz.trans hszπ.symm) =
          (1 : Fin 4).cast hszπ.symm := Fin.ext rfl
      rw [e1, e2, hs1]; simpa using (hpi 1).symm
    · have e1 : (⟨2, hv⟩ : Fin σ.size) = ⟨2, by omega⟩ := Fin.ext rfl
      have e2 : (⟨2, hv⟩ : Fin σ.size).cast (hsz.trans hszπ.symm) =
          (2 : Fin 4).cast hszπ.symm := Fin.ext rfl
      rw [e1, e2, hs2]; simpa using (hpi 2).symm
    · have e1 : (⟨3, hv⟩ : Fin σ.size) = ⟨3, by omega⟩ := Fin.ext rfl
      have e2 : (⟨3, hv⟩ : Fin σ.size).cast (hsz.trans hszπ.symm) =
          (3 : Fin 4).cast hszπ.symm := Fin.ext rfl
      rw [e1, e2, hs3]; simpa using (hpi 3).symm

private lemma startsWithOnePattern_three_of_val {π : PatternPerm} (hsz : π.size = 4)
    (hpi : (π.perm ((0 : Fin 4).cast hsz.symm)).val = 0) : StartsWithOnePattern 3 π := by
  have eq0 : (⟨0, π.size_pos⟩ : Fin π.size) = (0 : Fin 4).cast hsz.symm := Fin.ext rfl
  exact ⟨hsz, by rw [eq0]; exact hpi⟩

private lemma three_distinct_in_Icc_one_three {a b c : ℕ}
    (ha : a < 4) (hb : b < 4) (hc : c < 4)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 1 ∧ b = 3 ∧ c = 2) ∨
    (a = 2 ∧ b = 1 ∧ c = 3) ∨ (a = 2 ∧ b = 3 ∧ c = 1) ∨
    (a = 3 ∧ b = 1 ∧ c = 2) ∨ (a = 3 ∧ b = 2 ∧ c = 1) := by
  rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl <;>
    rcases (by omega : b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl <;> omega

/-- Exact enumeration of `StartsWithOnePattern 3`: the six patterns `(1, a_2, a_3, a_4)`. -/
theorem startsWithOnePattern_three_iff (σ : PatternPerm) :
    StartsWithOnePattern 3 σ ↔
      σ = perm1234 ∨ σ = perm1243 ∨ σ = perm1324 ∨
        σ = perm1342 ∨ σ = perm1423 ∨ σ = perm1432 := by
  constructor
  · rintro ⟨hsz, h0⟩
    let i0 : Fin σ.size := ⟨0, by omega⟩
    let i1 : Fin σ.size := ⟨1, by omega⟩
    let i2 : Fin σ.size := ⟨2, by omega⟩
    let i3 : Fin σ.size := ⟨3, by omega⟩
    have h0' : (σ.perm i0).val = 0 := h0
    have ha1_lt : (σ.perm i1).val < 4 := by have := (σ.perm i1).isLt; omega
    have ha2_lt : (σ.perm i2).val < 4 := by have := (σ.perm i2).isLt; omega
    have ha3_lt : (σ.perm i3).val < 4 := by have := (σ.perm i3).isLt; omega
    have hneq : ∀ {a b : Fin σ.size}, a.val ≠ b.val → (σ.perm a).val ≠ (σ.perm b).val :=
      fun hab hval ↦ hab (congrArg Fin.val (σ.perm.injective (Fin.ext hval)))
    have h10 : (σ.perm i1).val ≠ 0 :=
      fun h ↦ hneq (a := i1) (b := i0) (by dsimp [i1, i0]; omega) (h.trans h0'.symm)
    have h20 : (σ.perm i2).val ≠ 0 :=
      fun h ↦ hneq (a := i2) (b := i0) (by dsimp [i2, i0]; omega) (h.trans h0'.symm)
    have h30 : (σ.perm i3).val ≠ 0 :=
      fun h ↦ hneq (a := i3) (b := i0) (by dsimp [i3, i0]; omega) (h.trans h0'.symm)
    have h12 : (σ.perm i1).val ≠ (σ.perm i2).val := hneq (by dsimp [i1, i2]; omega)
    have h13 : (σ.perm i1).val ≠ (σ.perm i3).val := hneq (by dsimp [i1, i3]; omega)
    have h23 : (σ.perm i2).val ≠ (σ.perm i3).val := hneq (by dsimp [i2, i3]; omega)
    rcases three_distinct_in_Icc_one_three ha1_lt ha2_lt ha3_lt h10 h20 h30 h12 h13 h23 with
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl (eq_perm4_of_vals hsz size_perm1234 h0' h1 h2 h3 val_perm_perm1234)
    · exact Or.inr (Or.inl (eq_perm4_of_vals hsz size_perm1243 h0' h1 h2 h3 val_perm_perm1243))
    · exact Or.inr (Or.inr (Or.inl
        (eq_perm4_of_vals hsz size_perm1324 h0' h1 h2 h3 val_perm_perm1324)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (eq_perm4_of_vals hsz size_perm1342 h0' h1 h2 h3 val_perm_perm1342))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (eq_perm4_of_vals hsz size_perm1423 h0' h1 h2 h3 val_perm_perm1423)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (eq_perm4_of_vals hsz size_perm1432 h0' h1 h2 h3 val_perm_perm1432)))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact startsWithOnePattern_three_of_val size_perm1234 (val_perm_perm1234 0)
    · exact startsWithOnePattern_three_of_val size_perm1243 (val_perm_perm1243 0)
    · exact startsWithOnePattern_three_of_val size_perm1324 (val_perm_perm1324 0)
    · exact startsWithOnePattern_three_of_val size_perm1342 (val_perm_perm1342 0)
    · exact startsWithOnePattern_three_of_val size_perm1423 (val_perm_perm1423 0)
    · exact startsWithOnePattern_three_of_val size_perm1432 (val_perm_perm1432 0)

private lemma syracuse_no_short_cycle_aux {k m a b : ℕ} (hk : k ≤ 3) (hm : Odd m) (hm1 : 1 < m)
    (hge : ∀ n : ℕ, 1 ≤ n → n ≤ k → m ≤ Nat.collatzSyracuseStep^[n] m)
    (ha : a < b) (hb : b ≤ k)
    (heq : Nat.collatzSyracuseStep^[a] m = Nat.collatzSyracuseStep^[b] m) : False := by
  set x := Nat.collatzSyracuseStep^[a] m
  have hx_odd : Odd x := Nat.odd_iterate_collatzSyracuseStep hm a
  have hx_gt1 : 1 < x := by
    rcases Nat.eq_zero_or_pos a with ha0 | hapos
    · simpa [x, ha0] using hm1
    · exact lt_of_lt_of_le hm1 (hge a hapos (by omega))
  have hcyc : Nat.collatzSyracuseStep^[b - a] x = x := by
    change Nat.collatzSyracuseStep^[b - a] (Nat.collatzSyracuseStep^[a] m) =
      Nat.collatzSyracuseStep^[a] m
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel ha.le]
    exact heq.symm
  have hx1 : x = 1 := by
    have hd : b - a = 1 ∨ b - a = 2 ∨ b - a = 3 := by omega
    rcases hd with hd1 | hd2 | hd3
    · rw [hd1, Function.iterate_one] at hcyc
      exact (collatzSyracuseStep_eq_self_iff hx_odd).mp hcyc
    · rw [hd2] at hcyc
      exact (iterate_two_collatzSyracuseStep_eq_self_iff hx_odd).mp hcyc
    · rw [hd3] at hcyc
      exact (iterate_three_collatzSyracuseStep_eq_self_iff hx_odd).mp hcyc
  omega

/-- For `k ≤ 3`, odd `m > 1`, and `D(m) > k`, the `(k + 1)`-tuple `(m, S(m), ..., S^k(m))` has
distinct coordinates (because odd Syracuse orbits have no nontrivial 1-, 2-, or 3-cycles). -/
theorem injective_syracuseTuple_of_coe_lt_droppingTime_le_three {k m : ℕ} (hk : k ≤ 3)
    (hm : Odd m) (hm1 : 1 < m) (hdrop : (k : ℕ∞) < droppingTime m) :
    Function.Injective (syracuseTuple (k + 1) m) := by
  have hge : ∀ n : ℕ, 1 ≤ n → n ≤ k → m ≤ Nat.collatzSyracuseStep^[n] m :=
    (coe_lt_droppingTime_iff m k).mp hdrop
  intro i j hij
  have hij' : Nat.collatzSyracuseStep^[i.1] m = Nat.collatzSyracuseStep^[j.1] m := by
    simpa [syracuseTuple_apply] using hij
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact False.elim (syracuse_no_short_cycle_aux hk hm hm1 hge hlt (by omega) hij')
  · exact Fin.ext heq
  · exact False.elim (syracuse_no_short_cycle_aux hk hm hm1 hge hgt (by omega) hij'.symm)

/-- Unconditional characterization of `D(m) > k` for `k ≤ 3` and odd `m > 1`. -/
theorem coe_lt_droppingTime_iff_hasInitialStartsWithOne_of_le_three {k m : ℕ} (hk : k ≤ 3)
    (hm : Odd m) (hm1 : 1 < m) :
    (k : ℕ∞) < droppingTime m ↔ HasInitialStartsWithOne k m := by
  constructor
  · intro hdrop
    exact (coe_lt_droppingTime_and_inj_iff_hasInitialStartsWithOne hm).mp
      ⟨hdrop, injective_syracuseTuple_of_coe_lt_droppingTime_le_three hk hm hm1 hdrop⟩
  · intro hinit
    exact (coe_lt_droppingTime_of_hasInitialStartsWithOne hm1 hinit).1

/-- For odd `m > 1`, `D(m) > 1` iff `(m, S(m))` has permutation pattern `(1, 2)`. -/
theorem one_lt_droppingTime_iff {m : ℕ} (hm : Odd m) (hm1 : 1 < m) :
    (1 : ℕ∞) < droppingTime m ↔ HasSyracusePattern PatternPerm.perm12 m := by
  have hbase := coe_lt_droppingTime_iff_hasInitialStartsWithOne_of_le_three (k := 1) (by decide)
    hm hm1
  change (1 : ℕ∞) < droppingTime m ↔ _ at hbase
  rw [hbase, hasInitialStartsWithOne_def]
  simp only [startsWithOnePattern_one_iff, exists_eq_left]

/-- For odd `m > 1`, `D(m) ≤ 1` iff `(m, S(m))` has permutation pattern `(2, 1)`. -/
theorem droppingTime_le_one_iff {m : ℕ} (hm : Odd m) (hm1 : 1 < m) :
    droppingTime m ≤ (1 : ℕ∞) ↔ HasSyracusePattern PatternPerm.perm21 m := by
  have h1 := one_lt_droppingTime_iff hm hm1
  rw [hasSyracusePattern_perm12_iff] at h1
  rw [hasSyracusePattern_perm21_iff]
  have hne : Nat.collatzSyracuseStep m ≠ m := by
    intro heq
    have := (collatzSyracuseStep_eq_self_iff hm).mp heq
    omega
  constructor
  · intro hle
    have hnot : ¬ (1 : ℕ∞) < droppingTime m := not_lt.mpr hle
    have hnot_lt : ¬ m < Nat.collatzSyracuseStep m := fun hlt ↦ hnot (h1.mpr ⟨hm, hlt⟩)
    exact ⟨hm, by omega⟩
  · rintro ⟨_, hlt⟩
    exact not_lt.mp fun hgt ↦ absurd (h1.mp hgt).2 (by omega)

/-- Exact set equality `{m | Odd m ∧ 1 < m ∧ D(m) ≤ 1} = syracusePatternSet PatternPerm.perm21`. -/
theorem droppingTime_le_one_set_eq :
    {m : ℕ | Odd m ∧ 1 < m ∧ droppingTime m ≤ (1 : ℕ∞)} =
      syracusePatternSet PatternPerm.perm21 := by
  ext m
  simp only [Set.mem_ofPred_eq, mem_syracusePatternSet]
  constructor
  · rintro ⟨hm, hm1, hle⟩
    exact (droppingTime_le_one_iff hm hm1).mp hle
  · intro hpat
    have hpat' := hpat
    rw [← mem_syracusePatternSet, syracusePatternSet_perm21_eq] at hpat
    rcases hpat with ⟨hm, _, hm1⟩
    exact ⟨hm, hm1, (droppingTime_le_one_iff hm hm1).mpr hpat'⟩

/-- For odd `m > 1`, `D(m) > 2` iff `(m, S(m), S^2(m))` has pattern `(1, 2, 3)` or `(1, 3, 2)`. -/
theorem two_lt_droppingTime_iff {m : ℕ} (hm : Odd m) (hm1 : 1 < m) :
    (2 : ℕ∞) < droppingTime m ↔
      HasSyracusePattern PatternPerm.perm123 m ∨ HasSyracusePattern PatternPerm.perm132 m := by
  have hbase := coe_lt_droppingTime_iff_hasInitialStartsWithOne_of_le_three (k := 2) (by decide)
    hm hm1
  change (2 : ℕ∞) < droppingTime m ↔ _ at hbase
  rw [hbase, hasInitialStartsWithOne_def]
  simp only [startsWithOnePattern_two_iff, exists_eq_or_imp, exists_eq_left]

/-- For odd `m > 1`, `D(m) ≤ 2` iff `(m, S(m), S^2(m))` has pattern neither `(1, 2, 3)` nor
`(1, 3, 2)`. -/
theorem droppingTime_le_two_iff {m : ℕ} (hm : Odd m) (hm1 : 1 < m) :
    droppingTime m ≤ (2 : ℕ∞) ↔
      ¬ HasSyracusePattern PatternPerm.perm123 m ∧ ¬ HasSyracusePattern PatternPerm.perm132 m := by
  rw [← not_lt, two_lt_droppingTime_iff hm hm1, not_or]

/-- For odd `m > 1`, `D(m) > 3` iff `(m, S(m), S^2(m), S^3(m))` has one of the six patterns
`(1, a_2, a_3, a_4)`. -/
theorem three_lt_droppingTime_iff_six {m : ℕ} (hm : Odd m) (hm1 : 1 < m) :
    (3 : ℕ∞) < droppingTime m ↔
      HasSyracusePattern perm1234 m ∨ HasSyracusePattern perm1243 m ∨
        HasSyracusePattern perm1324 m ∨ HasSyracusePattern perm1342 m ∨
        HasSyracusePattern perm1423 m ∨ HasSyracusePattern perm1432 m := by
  have hbase := coe_lt_droppingTime_iff_hasInitialStartsWithOne_of_le_three (k := 3) (by decide)
    hm hm1
  change (3 : ℕ∞) < droppingTime m ↔ _ at hbase
  rw [hbase, hasInitialStartsWithOne_def]
  simp only [startsWithOnePattern_three_iff, exists_eq_or_imp, exists_eq_left]

/-- For odd `m > 1`, `D(m) > 3` iff `(m, S(m), S^2(m), S^3(m))` has pattern `(1, 2, 3, 4)`,
`(1, 2, 4, 3)`, or `(1, 3, 2, 4)`. -/
theorem three_lt_droppingTime_iff {m : ℕ} (hm : Odd m) (hm1 : 1 < m) :
    (3 : ℕ∞) < droppingTime m ↔
      HasSyracusePattern perm1234 m ∨ HasSyracusePattern perm1243 m ∨
        HasSyracusePattern perm1324 m := by
  rw [three_lt_droppingTime_iff_six hm hm1]
  simp only [not_hasSyracusePattern_perm1342, not_hasSyracusePattern_perm1423,
    not_hasSyracusePattern_perm1432, or_false]

/-- For odd `m > 1`, `D(m) ≤ 3` iff `(m, S(m), S^2(m), S^3(m))` does not have any of the six
patterns `(1, a_2, a_3, a_4)`. -/
theorem droppingTime_le_three_iff {m : ℕ} (hm : Odd m) (hm1 : 1 < m) :
    droppingTime m ≤ (3 : ℕ∞) ↔
      ¬ HasSyracusePattern perm1234 m ∧ ¬ HasSyracusePattern perm1243 m ∧
        ¬ HasSyracusePattern perm1324 m ∧ ¬ HasSyracusePattern perm1342 m ∧
        ¬ HasSyracusePattern perm1423 m ∧ ¬ HasSyracusePattern perm1432 m := by
  rw [← not_lt, three_lt_droppingTime_iff_six hm hm1]
  tauto

/-! ### 4. Section 6 Dropping Time Densities and Limits -/

private lemma hasRelativeDensity_omega_sdiff_one_sdiff {U : Set ℕ} (hU : U ⊆ omegaSet) {d : ℝ}
    (hUd : HasRelativeDensity U omegaSet d) :
    HasRelativeDensity ((omegaSet \ U) \ {1}) omegaSet (1 - d) := by
  have hcomp := hasRelativeDensity_sdiff_omega hU hUd
  have h0A : 0 ∉ omegaSet \ U := fun h ↦ absurd (mem_omegaSet.mp h.1) (by decide)
  have h0B : 0 ∉ (omegaSet \ U) \ {1} := fun h ↦ h0A h.1
  have hfin : ((omegaSet \ U) ∆ ((omegaSet \ U) \ {1})).Finite := by
    refine (Set.finite_singleton 1).subset fun m hm ↦ ?_
    simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_singleton_iff] at hm ⊢
    rcases hm with ⟨hm1, hnot⟩ | ⟨hm1, hnot⟩
    · by_contra hne
      exact hnot ⟨hm1, hne⟩
    · exact absurd hm1.1 hnot
  exact HasRelativeDensity.congr_symmDiff_omega h0A h0B hfin hcomp

private lemma droppingTime_le_two_set_eq :
    {m : ℕ | Odd m ∧ 1 < m ∧ droppingTime m ≤ (2 : ℕ∞)} =
      (omegaSet \ (syracusePatternSet PatternPerm.perm123 ∪
        syracusePatternSet PatternPerm.perm132)) \ {1} := by
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_omegaSet, Set.mem_union,
    mem_syracusePatternSet, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hm, hm1, hle⟩
    have hnot := (droppingTime_le_two_iff hm hm1).mp hle
    exact ⟨⟨hm, not_or.mpr hnot⟩, by omega⟩
  · rintro ⟨⟨hm, hnot⟩, hne1⟩
    have hm1 : 1 < m := by
      have := pos_of_mem_omegaSet (mem_omegaSet.mpr hm)
      omega
    exact ⟨hm, hm1, (droppingTime_le_two_iff hm hm1).mpr (not_or.mp hnot)⟩

/-- The six length-4 permutation patterns of the form `(1, a_2, a_3, a_4)`. -/
def sixStartsWithOneQuads : Finset PatternPerm :=
  {perm1234, perm1243, perm1324, perm1342, perm1423, perm1432}

/-- Definitional unfolding of `sixStartsWithOneQuads`. -/
lemma sixStartsWithOneQuads_def :
    sixStartsWithOneQuads = {perm1234, perm1243, perm1324, perm1342, perm1423, perm1432} := by rfl

private lemma droppingTime_le_three_set_eq :
    {m : ℕ | Odd m ∧ 1 < m ∧ droppingTime m ≤ (3 : ℕ∞)} =
      (omegaSet \ ⋃ σ ∈ sixStartsWithOneQuads, syracusePatternSet σ) \ {1} := by
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_omegaSet, Set.mem_iUnion, exists_prop,
    mem_syracusePatternSet, Set.mem_singleton_iff, sixStartsWithOneQuads_def, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hm, hm1, hle⟩
    have hnot := (droppingTime_le_three_iff hm hm1).mp hle
    refine ⟨⟨hm, ?_⟩, by omega⟩
    rintro ⟨σ, (rfl | rfl | rfl | rfl | rfl | rfl), hpat⟩ <;> tauto
  · rintro ⟨⟨hm, hnot⟩, hne1⟩
    have hm1 : 1 < m := by
      have := pos_of_mem_omegaSet (mem_omegaSet.mpr hm)
      omega
    refine ⟨hm, hm1, (droppingTime_le_three_iff hm hm1).mpr ?_⟩
    refine ⟨fun h ↦ hnot ⟨perm1234, Or.inl rfl, h⟩,
      fun h ↦ hnot ⟨perm1243, Or.inr (Or.inl rfl), h⟩,
      fun h ↦ hnot ⟨perm1324, Or.inr (Or.inr (Or.inl rfl)), h⟩,
      fun h ↦ hnot ⟨perm1342, Or.inr (Or.inr (Or.inr (Or.inl rfl))), h⟩,
      fun h ↦ hnot ⟨perm1423, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), h⟩,
      fun h ↦ hnot ⟨perm1432, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), h⟩⟩

private def sixQuadList : Fin 6 → List ℕ :=
  ![[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1]]

private lemma sixQuadList_len (i : Fin 6) : (sixQuadList i).length = 4 := by
  fin_cases i <;> rfl

private lemma sixQuadList_inj :
    ∀ i j : Fin 6,
      (∀ k : Fin 4,
        (sixQuadList i)[k.val]'(by rw [sixQuadList_len]; exact k.isLt) =
          (sixQuadList j)[k.val]'(by rw [sixQuadList_len]; exact k.isLt)) → i = j := by
  decide

/-- Sum of the permutation densities of the six patterns `(1, a_2, a_3, a_4)` equals `1 / 4`. -/
theorem six_startsWithOne_quad_density :
    HasRelativeDensity (⋃ σ ∈ sixStartsWithOneQuads, syracusePatternSet σ) omegaSet (1 / 4) := by
  let f : Fin 6 → PatternPerm := ![perm1234, perm1243, perm1324, perm1342, perm1423, perm1432]
  let d : Fin 6 → ℝ := ![1 / 8, 1 / 16, 1 / 16, 0, 0, 0]
  have hsz : ∀ i : Fin 6, (f i).size = 4 := fun i ↦ by
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact size_perm1234
    · exact size_perm1243
    · exact size_perm1324
    · exact size_perm1342
    · exact size_perm1423
    · exact size_perm1432
  have hL : ∀ (i : Fin 6) (k : Fin 4),
      ((f i).perm (k.cast (hsz i).symm)).val =
        (sixQuadList i)[k.val]'(by rw [sixQuadList_len]; exact k.isLt) := by
    intro i k
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact val_perm_perm1234 k
    · exact val_perm_perm1243 k
    · exact val_perm_perm1324 k
    · exact val_perm_perm1342 k
    · exact val_perm_perm1423 k
    · exact val_perm_perm1432 k
  have hperm_eq : ∀ {σ τ : PatternPerm} (heq : σ = τ) (hσ : σ.size = 4) (hτ : τ.size = 4)
      (k : Fin 4), (σ.perm (k.cast hσ.symm)).val = (τ.perm (k.cast hτ.symm)).val := by
    rintro σ _ rfl hσ hτ k
    rfl
  have hf_inj : Function.Injective f := by
    intro i j hij
    refine sixQuadList_inj i j fun k ↦ ?_
    calc
      (sixQuadList i)[k.val]'(by rw [sixQuadList_len]; exact k.isLt) =
          ((f i).perm (k.cast (hsz i).symm)).val := (hL i k).symm
      _ = ((f j).perm (k.cast (hsz j).symm)).val := hperm_eq hij (hsz i) (hsz j) k
      _ = (sixQuadList j)[k.val]'(by rw [sixQuadList_len]; exact k.isLt) := hL j k
  have hbi := hasRelativeDensity_biUnion_omega (Finset.univ : Finset (Fin 6))
    (fun i _ ↦ zero_not_mem_syracusePatternSet (f i))
    (fun i _ j _ hij ↦ disjoint_syracusePatternSet_of_ne ((hsz i).trans (hsz j).symm)
      fun heq ↦ hij (hf_inj heq))
    (d := d) fun i _ ↦ by
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [f, d, ← hasPermDensity_iff_hasRelativeDensity] using theorem_quad_123.2.2.2.1
      · simpa [f, d, ← hasPermDensity_iff_hasRelativeDensity] using theorem_quad_123.2.2.2.2.1
      · simpa [f, d, ← hasPermDensity_iff_hasRelativeDensity] using theorem_quad_132.2.2.2.1
      · simpa [f, d, ← hasPermDensity_iff_hasRelativeDensity] using
          theorem_quad_123.2.2.2.2.2.2.1
      · simpa [f, d, ← hasPermDensity_iff_hasRelativeDensity] using theorem_quad_132.2.2.2.2.2.1
      · simpa [f, d, ← hasPermDensity_iff_hasRelativeDensity] using
          theorem_quad_132.2.2.2.2.2.2.1
  have hU : (⋃ i ∈ (Finset.univ : Finset (Fin 6)), syracusePatternSet (f i)) =
      ⋃ σ ∈ sixStartsWithOneQuads, syracusePatternSet σ := by
    ext m
    simp only [Set.mem_iUnion, Finset.mem_univ, sixStartsWithOneQuads_def, Finset.mem_insert,
      Finset.mem_singleton, exists_prop]
    constructor
    · rintro ⟨i, _, hm⟩
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨perm1234, Or.inl rfl, hm⟩
      · exact ⟨perm1243, Or.inr (Or.inl rfl), hm⟩
      · exact ⟨perm1324, Or.inr (Or.inr (Or.inl rfl)), hm⟩
      · exact ⟨perm1342, Or.inr (Or.inr (Or.inr (Or.inl rfl))), hm⟩
      · exact ⟨perm1423, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hm⟩
      · exact ⟨perm1432, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), hm⟩
    · rintro ⟨σ, (rfl | rfl | rfl | rfl | rfl | rfl), hm⟩
      · exact ⟨0, trivial, hm⟩
      · exact ⟨1, trivial, hm⟩
      · exact ⟨2, trivial, hm⟩
      · exact ⟨3, trivial, hm⟩
      · exact ⟨4, trivial, hm⟩
      · exact ⟨5, trivial, hm⟩
  have hsum : ∑ i : Fin 6, d i = 1 / 4 := by
    simp only [d, Fin.sum_univ_six, Matrix.cons_val_zero]
    norm_num
  rwa [hU, hsum] at hbi

/-- Relative density of `{m | Odd m ∧ 1 < m ∧ D(m) ≤ 1}` in `omegaSet` equals `1 / 2`. -/
theorem droppingTime_le_one_density :
    HasRelativeDensity {m : ℕ | Odd m ∧ 1 < m ∧ droppingTime m ≤ (1 : ℕ∞)} omegaSet (1 / 2) := by
  rw [droppingTime_le_one_set_eq, ← hasPermDensity_iff_hasRelativeDensity]
  exact theorem_pairs_densities.2

/-- Relative density of `{m | Odd m ∧ 1 < m ∧ D(m) ≤ 2}` in `omegaSet` equals `5 / 8`. -/
theorem droppingTime_le_two_density :
    HasRelativeDensity {m : ℕ | Odd m ∧ 1 < m ∧ droppingTime m ≤ (2 : ℕ∞)} omegaSet (5 / 8) := by
  rw [droppingTime_le_two_set_eq]
  have hdisj : Disjoint (syracusePatternSet PatternPerm.perm123)
      (syracusePatternSet PatternPerm.perm132) :=
    disjoint_syracusePatternSet_of_ne PatternPerm.size_perm132.symm (by decide)
  have h123 : HasRelativeDensity (syracusePatternSet PatternPerm.perm123) omegaSet (1 / 4) :=
    (hasPermDensity_iff_hasRelativeDensity _ _).mp theorem_triples.1
  have h132 : HasRelativeDensity (syracusePatternSet PatternPerm.perm132) omegaSet (1 / 8) :=
    (hasPermDensity_iff_hasRelativeDensity _ _).mp theorem_triples.2.1
  have hu := h123.union_disjoint_omega (zero_not_mem_syracusePatternSet _)
    (zero_not_mem_syracusePatternSet _) hdisj h132
  have hsub : syracusePatternSet PatternPerm.perm123 ∪ syracusePatternSet PatternPerm.perm132 ⊆
      omegaSet := Set.union_subset (syracusePatternSet_subset_omegaSet _)
    (syracusePatternSet_subset_omegaSet _)
  have hcomp := hasRelativeDensity_omega_sdiff_one_sdiff hsub hu
  norm_num at hcomp
  exact hcomp

/-- Relative density of `{m | Odd m ∧ 1 < m ∧ D(m) ≤ 3}` in `omegaSet` equals `3 / 4`. -/
theorem droppingTime_le_three_density :
    HasRelativeDensity {m : ℕ | Odd m ∧ 1 < m ∧ droppingTime m ≤ (3 : ℕ∞)} omegaSet (3 / 4) := by
  rw [droppingTime_le_three_set_eq]
  have hsub : (⋃ σ ∈ sixStartsWithOneQuads, syracusePatternSet σ) ⊆ omegaSet :=
    Set.iUnion₂_subset fun σ _ ↦ syracusePatternSet_subset_omegaSet σ
  have hcomp := hasRelativeDensity_omega_sdiff_one_sdiff hsub six_startsWithOne_quad_density
  norm_num at hcomp
  exact hcomp

/-- Bridge from natural-index density `(countingFn A M) / (M / 2) → d` to real-variable density
`(countingFn A ⌊x⌋₊) / (x / 2) → d`. -/
theorem tendsto_countingFn_floor_div_half {A : Set ℕ} {d : ℝ}
    (h : Filter.Tendsto (fun M : ℕ ↦ (countingFn A M : ℝ) / ((M : ℝ) / 2))
      Filter.atTop (nhds d)) :
    Filter.Tendsto (fun x : ℝ ↦ (countingFn A (Nat.floor x) : ℝ) / (x / 2))
      Filter.atTop (nhds d) := by
  have hfl : Filter.Tendsto (fun x : ℝ ↦ Nat.floor x) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun x hx ↦ Nat.le_floor hx⟩
  have hcomp := h.comp hfl
  have hinv_x : Filter.Tendsto (fun x : ℝ ↦ 1 - 1 / x) Filter.atTop (nhds (1 : ℝ)) := by
    simpa [one_div] using
      tendsto_const_nhds (x := (1 : ℝ)).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        tendsto_id)
  have hratio : Filter.Tendsto (fun x : ℝ ↦ (Nat.floor x : ℝ) / x) Filter.atTop (nhds (1 : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv_x tendsto_const_nhds ?_ ?_
    · refine Filter.eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
      have hlt := Nat.lt_floor_add_one x
      rw [le_div_iff₀ hx0]
      have : (1 - 1 / x) * x = x - 1 := by field_simp
      rw [this]
      linarith
    · refine Filter.eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
      exact (div_le_one hx0).mpr (Nat.floor_le hx0.le)
  have hprod := hcomp.mul hratio
  rw [mul_one] at hprod
  refine Filter.Tendsto.congr' ?_ hprod
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  have hfx1 : 1 ≤ Nat.floor x := Nat.le_floor (by simpa using hx)
  have hfx0 : (Nat.floor x : ℝ) ≠ 0 := by exact_mod_cast (by omega : Nat.floor x ≠ 0)
  have hx0 : x ≠ 0 := by linarith
  dsimp only [Function.comp_def]
  field_simp

/-- Dropping-time asymptotic density limits (`ℕ`-indexed): `N_1(M)/(M/2) → 1/2`,
`N_2(M)/(M/2) → 5/8`, and `N_3(M)/(M/2) → 3/4` as `M → ∞`. -/
theorem theorem_dropping_time :
    Filter.Tendsto (fun M : ℕ ↦ (droppingCount 1 M : ℝ) / ((M : ℝ) / 2))
        Filter.atTop (nhds (1 / 2)) ∧
      Filter.Tendsto (fun M : ℕ ↦ (droppingCount 2 M : ℝ) / ((M : ℝ) / 2))
        Filter.atTop (nhds (5 / 8)) ∧
      Filter.Tendsto (fun M : ℕ ↦ (droppingCount 3 M : ℝ) / ((M : ℝ) / 2))
        Filter.atTop (nhds (3 / 4)) := by
  simp only [droppingCount_def]
  exact ⟨hasRelativeDensity_omega_iff_tendsto_half.mp droppingTime_le_one_density,
    hasRelativeDensity_omega_iff_tendsto_half.mp droppingTime_le_two_density,
    hasRelativeDensity_omega_iff_tendsto_half.mp droppingTime_le_three_density⟩

/-- For any real `x ≥ 0`, `droppingCount k (Nat.floor x)` equals the number of odd positive
integers `m` with `(m : ℝ) ≤ x` and `droppingTime m ≤ (k : ℕ∞)`. -/
theorem droppingCount_eq_card_real_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    droppingCount k (Nat.floor x) =
      ((Finset.Icc 1 (Nat.floor x)).filter
        (fun m : ℕ ↦ Odd m ∧ 1 < m ∧ (m : ℝ) ≤ x ∧ droppingTime m ≤ (k : ℕ∞))).card := by
  classical
  rw [droppingCount_def, countingFn_def]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨hm1, hmf⟩, hm_odd, hm_gt1, hle⟩ ↦
    ⟨⟨hm1, hmf⟩, hm_odd, hm_gt1, (Nat.le_floor_iff hx).mp hmf, hle⟩, ?_⟩
  rintro ⟨⟨hm1, hmf⟩, hm_odd, hm_gt1, _, hle⟩
  exact ⟨⟨hm1, hmf⟩, hm_odd, hm_gt1, hle⟩

/-- Dropping-time asymptotic density limits (`ℝ`-indexed): `N_1(x)/(x/2) → 1/2`,
`N_2(x)/(x/2) → 5/8`, and `N_3(x)/(x/2) → 3/4` as `x → ∞`. -/
theorem theorem_dropping_time_real :
    Filter.Tendsto (fun x : ℝ ↦ (droppingCount 1 (Nat.floor x) : ℝ) / (x / 2))
        Filter.atTop (nhds (1 / 2)) ∧
      Filter.Tendsto (fun x : ℝ ↦ (droppingCount 2 (Nat.floor x) : ℝ) / (x / 2))
        Filter.atTop (nhds (5 / 8)) ∧
      Filter.Tendsto (fun x : ℝ ↦ (droppingCount 3 (Nat.floor x) : ℝ) / (x / 2))
        Filter.atTop (nhds (3 / 4)) := by
  simp only [droppingCount_def]
  exact ⟨tendsto_countingFn_floor_div_half
      (hasRelativeDensity_omega_iff_tendsto_half.mp droppingTime_le_one_density),
    tendsto_countingFn_floor_div_half
      (hasRelativeDensity_omega_iff_tendsto_half.mp droppingTime_le_two_density),
    tendsto_countingFn_floor_div_half
      (hasRelativeDensity_omega_iff_tendsto_half.mp droppingTime_le_three_density)⟩

end Papers.arxiv_2308_00644
