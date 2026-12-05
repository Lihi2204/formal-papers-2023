/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Brown, Carson Cheng, Tanner Jacobi,
   Maia Karpovich, Matthias Merzenich, David Raucci, Mitchell Riley, "Conway's Game of Life is
   Omniperiodic", arXiv:2312.02799 (v1), https://arxiv.org/abs/2312.02799v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2312_02799.BitboardWitness
public import Papers.arxiv_2312_02799.GalleryLow

/-!
# Special Oscillators, Strict Volatility Certificates, and Tumbler Disproof

Formalizes the remaining finite oscillators and strict-volatility claims in
`omniperiodicity.tex` (`arXiv:2312.02799v1`):

* Section 2.4 (lines 366–372): general disjoint LCM period-multiplier construction
  (`exists_isFiniteOscillator_lcm`, `exists_isFiniteOscillator_lcm_trivial`) showing that
  non-interacting oscillators of periods `m` and `n` form a period-`lcm m n` oscillator that is
  trivial whenever `¬ m ∣ n ∧ ¬ n ∣ m`, together with the concrete `p12-trivial` witness formed by
  welding the period-`3` jam and period-`4` mold (`isFiniteOscillator_p12Trivial`,
  `not_hasLeastPeriod_p12Trivial`, `not_isStrictlyVolatile_p12Trivial`).
* Section 2.7 (lines 571–581): strict-volatility certificates for `(p8)` Figure eight,
  `(p15)` Pentadecathlon, `Rob's p16`, `(p2)` phoenix (`p2-volatile`), and `statorless p5`
  (`p5-volatile`).
* Section 2.7 (line 580) counterexample: `(p14)` Tumbler (`gallery14Config`) is **not** strictly
  volatile of period `14`, because cell `(2, 4)` (and five symmetric cells) is live and repeats
  with period `7`.

## Main declarations

* `Papers.arxiv_2312_02799.exists_isFiniteOscillator_lcm`
* `Papers.arxiv_2312_02799.exists_isFiniteOscillator_lcm_trivial`
* `Papers.arxiv_2312_02799.isFiniteOscillator_p12Trivial`
* `Papers.arxiv_2312_02799.not_hasLeastPeriod_p12Trivial`
* `Papers.arxiv_2312_02799.not_isStrictlyVolatile_p12Trivial`
* `Papers.arxiv_2312_02799.isStrictlyVolatile_gallery8`
* `Papers.arxiv_2312_02799.isStrictlyVolatile_gallery15`
* `Papers.arxiv_2312_02799.isStrictlyVolatile_robsP16`
* `Papers.arxiv_2312_02799.isStrictlyVolatile_p2Volatile`
* `Papers.arxiv_2312_02799.isStrictlyVolatile_p5Volatile`
* `Papers.arxiv_2312_02799.not_isStrictlyVolatile_gallery14`
* `Papers.arxiv_2312_02799.gallery14_period7_cells`

## Source correspondence

* Section 2.4 (lines 366–372): `exists_isFiniteOscillator_lcm`,
  `exists_isFiniteOscillator_lcm_trivial`, `p12TrivialConfig`, `isFiniteOscillator_p12Trivial`,
  `not_hasLeastPeriod_p12Trivial`, `not_isStrictlyVolatile_p12Trivial`.
* Section 2.7 (lines 571–581): strict-volatility witnesses and tumbler counterexample.

## Formalization notes

* Section 2.7 (line 580) states that among the oscillators displayed earlier in the paper,
  Figure eight (`p8`), Tumbler (`p14`), Pentadecathlon (`p15`), and Rob's `p16` are strictly
  volatile. While `p8`, `p15`, and Rob's `p16` are indeed strictly volatile, `(p14)` Tumbler is
  not: six cells in its `11 × 9` orbit (including `(2, 4)`) oscillate with period `7 < 14`, proved
  in `not_isStrictlyVolatile_gallery14`.
-/

@[expose] public section

namespace Papers.arxiv_2312_02799

private lemma isFiniteOscillator_conwayLife_shift (v : ℤ × ℤ) {y : ℤ × ℤ → Bool} {n : ℕ}
    (hy : Dynamics.IsFiniteOscillator Dynamics.conwayLife y n) :
    Dynamics.IsFiniteOscillator Dynamics.conwayLife (SymbolicDynamics.FullShift.shift v y) n := by
  refine ⟨hy.1.shift v, ?_, hy.2.pos, ?_⟩
  · rcases hy.2.nonempty with ⟨c₀, hc₀⟩
    refine ⟨c₀ - v, ?_⟩
    simpa [SymbolicDynamics.FullShift.shift_apply, add_sub_cancel] using hc₀
  · have hper : Function.IsPeriodicPt Dynamics.conwayLife n (SymbolicDynamics.FullShift.shift v y)
    := by
      change Dynamics.conwayLife^[n] (SymbolicDynamics.FullShift.shift v y) =
        SymbolicDynamics.FullShift.shift v y
      rw [Dynamics.conwayLife_def, Dynamics.outerTotalisticCA_iterate_shift,
        ← Dynamics.conwayLife_def, hy.2.iterate_eq]
    refine Nat.dvd_antisymm (Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper) ?_
    let p := Function.minimalPeriod Dynamics.conwayLife (SymbolicDynamics.FullShift.shift v y)
    have hp : Dynamics.conwayLife^[p] (SymbolicDynamics.FullShift.shift v y) =
        SymbolicDynamics.FullShift.shift v y :=
      Function.isPeriodicPt_minimalPeriod _ _
    rw [Dynamics.conwayLife_def, Dynamics.outerTotalisticCA_iterate_shift,
      ← Dynamics.conwayLife_def] at hp
    have hpy : Dynamics.conwayLife^[p] y = y := by
      funext c
      have h := congrFun hp (c - v)
      simpa [SymbolicDynamics.FullShift.shift_apply, add_sub_cancel] using h
    exact hy.2.minimalPeriod_eq ▸ Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hpy

/-- **Section 2.4 LCM period-multiplier construction**: given finite oscillators `x` of period `m`
and `y` of period `n` in Conway's Game of Life, there is an explicit lattice shift `v` bounding
the finite supports of their full orbits such that the union `z` of `x` and `shift v y` is a
finite oscillator of exact period `Nat.lcm m n`. Moreover, whenever `¬ m ∣ n ∧ ¬ n ∣ m`, no cell of
`z` has least period `Nat.lcm m n`, and in particular `z` is not strictly volatile. -/
theorem exists_isFiniteOscillator_lcm {x y : ℤ × ℤ → Bool} {m n : ℕ}
    (hx : Dynamics.IsFiniteOscillator Dynamics.conwayLife x m)
    (hy : Dynamics.IsFiniteOscillator Dynamics.conwayLife y n) :
    ∃ v : ℤ × ℤ,
      let z := Dynamics.configUnion x (SymbolicDynamics.FullShift.shift v y)
      Dynamics.IsFiniteOscillator Dynamics.conwayLife z (Nat.lcm m n) ∧
        (¬ m ∣ n ∧ ¬ n ∣ m →
          (∀ c : ℤ × ℤ,
            ¬ Dynamics.HasLeastPeriod (fun t ↦ (Dynamics.conwayLife^[t] z) c) (Nat.lcm m n)) ∧
          ¬ Dynamics.IsStrictlyVolatile Dynamics.conwayLife z (Nat.lcm m n)) := by
  classical
  have hm : 0 < m := hx.2.pos
  have hn : 0 < n := hy.2.pos
  have hfinX : ∀ k : ℕ, {c : ℤ × ℤ | (Dynamics.conwayLife^[k] x) c = true}.Finite := fun k ↦ by
    rw [Dynamics.conwayLife_def]
    exact Dynamics.isFinitePattern_outerTotalisticCA_iterate (by decide) k hx.1
  have hfinY : ∀ k : ℕ, {c : ℤ × ℤ | (Dynamics.conwayLife^[k] y) c = true}.Finite := fun k ↦ by
    rw [Dynamics.conwayLife_def]
    exact Dynamics.isFinitePattern_outerTotalisticCA_iterate (by decide) k hy.1
  let Sx : Finset (ℤ × ℤ) := (Finset.range m).biUnion fun k ↦ (hfinX k).toFinset
  let Sy : Finset (ℤ × ℤ) := (Finset.range n).biUnion fun k ↦ (hfinY k).toFinset
  have hmemX : ∀ (t : ℕ) {a : ℤ × ℤ}, (Dynamics.conwayLife^[t] x) a = true → a ∈ Sx := by
    intro t a ha
    have hmod : Dynamics.conwayLife^[t] x = Dynamics.conwayLife^[t % m] x := by
      conv_lhs => rw [← Nat.mod_add_div t m, Function.iterate_add_apply]
      rw [(hx.2.periodic.mul_const (t / m)).eq]
    rw [hmod] at ha
    exact Finset.mem_biUnion.mpr ⟨t % m, Finset.mem_range.mpr (Nat.mod_lt t hm),
      (hfinX (t % m)).mem_toFinset.mpr ha⟩
  have hmemY : ∀ (t : ℕ) {b : ℤ × ℤ}, (Dynamics.conwayLife^[t] y) b = true → b ∈ Sy := by
    intro t b hb
    have hmod : Dynamics.conwayLife^[t] y = Dynamics.conwayLife^[t % n] y := by
      conv_lhs => rw [← Nat.mod_add_div t n, Function.iterate_add_apply]
      rw [(hy.2.periodic.mul_const (t / n)).eq]
    rw [hmod] at hb
    exact Finset.mem_biUnion.mpr ⟨t % n, Finset.mem_range.mpr (Nat.mod_lt t hn),
      (hfinY (t % n)).mem_toFinset.mpr hb⟩
  let mx := Sx.sup fun p : ℤ × ℤ ↦ p.1.natAbs
  let my := Sy.sup fun p : ℤ × ℤ ↦ p.1.natAbs
  let v : ℤ × ℤ := ((mx + my + 3 : ℕ), 0)
  have hsep : ∀ t₁ t₂ : ℕ,
      Dynamics.IsSeparated {c | (Dynamics.conwayLife^[t₁] x) c = true}
        {c | (Dynamics.conwayLife^[t₂] (SymbolicDynamics.FullShift.shift v y)) c = true} 3 := by
    intro t₁ t₂ a ha c hc
    rw [Dynamics.conwayLife_def, Dynamics.outerTotalisticCA_iterate_shift,
      ← Dynamics.conwayLife_def] at hc
    change (SymbolicDynamics.FullShift.shift v (Dynamics.conwayLife^[t₂] y)) c = true at hc
    rw [SymbolicDynamics.FullShift.shift_apply] at hc
    have ha' : a ∈ Sx := hmemX t₁ ha
    have hb' : v + c ∈ Sy := hmemY t₂ hc
    have hax : a.1.natAbs ≤ mx := Finset.le_sup (f := fun p : ℤ × ℤ ↦ p.1.natAbs) ha'
    have hby : (v + c).1.natAbs ≤ my := Finset.le_sup (f := fun p : ℤ × ℤ ↦ p.1.natAbs) hb'
    have hv1 : v.1 = (mx + my + 3 : ℕ) := rfl
    have hfst : (v + c).1 = v.1 + c.1 := rfl
    have hdiff : 3 ≤ (a.1 - c.1).natAbs := by omega
    exact hdiff.trans (le_max_left _ _)
  have hy_shift :
      Dynamics.IsFiniteOscillator Dynamics.conwayLife (SymbolicDynamics.FullShift.shift v y) n :=
    isFiniteOscillator_conwayLife_shift v hy
  have hosc :
      Dynamics.IsFiniteOscillator Dynamics.conwayLife
        (Dynamics.configUnion x (SymbolicDynamics.FullShift.shift v y)) (Nat.lcm m n) := by
    rw [Dynamics.conwayLife_def] at hx hy_shift ⊢
    have hsep' : ∀ t₁ t₂ : ℕ,
        Dynamics.IsSeparated {c | ((Dynamics.outerTotalisticCA {3} {2, 3})^[t₁] x) c = true}
          {c | ((Dynamics.outerTotalisticCA {3} {2, 3})^[t₂]
            (SymbolicDynamics.FullShift.shift v y)) c = true} 3 := by
      simpa [Dynamics.conwayLife_def] using hsep
    exact Dynamics.isFiniteOscillator_configUnion_lcm (by decide) hx hy_shift hsep'
  refine ⟨v, hosc, ?_⟩
  rintro ⟨hm_ndvd, hn_ndvd⟩
  have hiter : ∀ t : ℕ,
      Dynamics.conwayLife^[t] (Dynamics.configUnion x (SymbolicDynamics.FullShift.shift v y)) =
        Dynamics.configUnion (Dynamics.conwayLife^[t] x)
          (Dynamics.conwayLife^[t] (SymbolicDynamics.FullShift.shift v y)) := by
    intro t
    rw [Dynamics.conwayLife_def]
    exact Dynamics.outerTotalisticCA_iterate_configUnion_of_isSeparated (by decide) fun k _ ↦ by
      simpa [Dynamics.conwayLife_def] using hsep k k
  have hcell : ∀ c : ℤ × ℤ,
      ¬ Dynamics.HasLeastPeriod
          (fun t ↦
            (Dynamics.conwayLife^[t]
              (Dynamics.configUnion x (SymbolicDynamics.FullShift.shift v y))) c)
          (Nat.lcm m n) := by
    intro c hlp
    by_cases hx_ever : ∃ t₁ : ℕ, (Dynamics.conwayLife^[t₁] x) c = true
    · rcases hx_ever with ⟨t₁, ht₁⟩
      have hy_false : ∀ t₂ : ℕ,
          (Dynamics.conwayLife^[t₂] (SymbolicDynamics.FullShift.shift v y)) c = false := by
        intro t₂
        have hdisj := (hsep t₁ t₂).disjoint (by decide)
        exact Bool.eq_false_iff.mpr fun hc ↦ Set.disjoint_left.mp hdisj ht₁ hc
      have hper_m : Function.Periodic
          (fun t ↦
            (Dynamics.conwayLife^[t]
              (Dynamics.configUnion x (SymbolicDynamics.FullShift.shift v y))) c) m := by
        intro t
        simp only [hiter, Dynamics.configUnion_apply, hy_false, Bool.or_false]
        rw [Function.iterate_add_apply, hx.2.iterate_eq]
      exact hn_ndvd (Nat.dvd_trans (Nat.dvd_lcm_right m n) (hlp.dvd_of_periodic hper_m))
    · push Not at hx_ever
      have hx_false : ∀ t₁ : ℕ, (Dynamics.conwayLife^[t₁] x) c = false :=
        fun t₁ ↦ Bool.eq_false_iff.mpr (hx_ever t₁)
      have hper_n : Function.Periodic
          (fun t ↦
            (Dynamics.conwayLife^[t]
              (Dynamics.configUnion x (SymbolicDynamics.FullShift.shift v y))) c) n := by
        intro t
        simp only [hiter, Dynamics.configUnion_apply, hx_false, Bool.false_or]
        rw [Function.iterate_add_apply, hy_shift.2.iterate_eq]
      exact hm_ndvd (Nat.dvd_trans (Nat.dvd_lcm_left m n) (hlp.dvd_of_periodic hper_n))
  refine ⟨hcell, ?_⟩
  intro ⟨_, hvol⟩
  rcases hosc.2.nonempty with ⟨c₀, hc₀⟩
  exact hcell c₀ (hvol c₀ ⟨0, by simpa using hc₀⟩)

/-- **Section 2.4 trivial LCM period-multiplier corollary**: when neither `m ∣ n` nor `n ∣ m`,
the disjoint union of `x` and `shift v y` is a finite oscillator of period `Nat.lcm m n` that is
trivial (no cell oscillates at full period `Nat.lcm m n`, so it is not strictly volatile). -/
theorem exists_isFiniteOscillator_lcm_trivial {x y : ℤ × ℤ → Bool} {m n : ℕ}
    (hx : Dynamics.IsFiniteOscillator Dynamics.conwayLife x m)
    (hy : Dynamics.IsFiniteOscillator Dynamics.conwayLife y n)
    (hm : ¬ m ∣ n) (hn : ¬ n ∣ m) :
    ∃ v : ℤ × ℤ,
      let z := Dynamics.configUnion x (SymbolicDynamics.FullShift.shift v y)
      Dynamics.IsFiniteOscillator Dynamics.conwayLife z (Nat.lcm m n) ∧
        (∀ c : ℤ × ℤ,
          ¬ Dynamics.HasLeastPeriod (fun t ↦ (Dynamics.conwayLife^[t] z) c) (Nat.lcm m n)) ∧
        ¬ Dynamics.IsStrictlyVolatile Dynamics.conwayLife z (Nat.lcm m n) := by
  obtain ⟨v, hosc, htriv⟩ := exists_isFiniteOscillator_lcm hx hy
  exact ⟨v, hosc, htriv ⟨hm, hn⟩⟩

/-- Initial `14 × 14` packed bitboard for the welded period-`12` oscillator `p12-trivial`. -/
def p12TrivialBitboard : ℕ :=
  0xe000201080a402403601200a8024010002800000

/-- Welded period-`12` oscillator (`p12-trivial`) decoded onto `ℤ × ℤ → Bool`. -/
def p12TrivialConfig : ℤ × ℤ → Bool :=
  Dynamics.decodeBitboard 14 14 p12TrivialBitboard

/-- Definitional expansion of `p12TrivialConfig`. -/
theorem p12TrivialConfig_def :
    p12TrivialConfig =
      Dynamics.decodeBitboard 14 14
        p12TrivialBitboard := rfl

private def p12TrivialTrace : List ℕ := [
    0x10004003401180a002403601200a807401c000000000,
    0x4003601780a00240360120128004016002000000,
    0xe000201080a4024036012002803400e003000000,
    0x10004003401180a002403601200a8024010002800000,
    0x4003601780a002403601200a807401c000000000,
    0xe000201080a40240360120128004016002000000,
    0x10004003401180a0024036012002803400e003000000,
    0x4003601780a002403601200a8024010002800000,
    0xe000201080a402403601200a807401c000000000,
    0x10004003401180a00240360120128004016002000000,
    0x4003601780a0024036012002803400e003000000,
    0xe000201080a402403601200a8024010002800000
  ]

/-- `p12-trivial` is a finite oscillator of `Dynamics.conwayLife` of exact period `12`. -/
theorem isFiniteOscillator_p12Trivial :
    Dynamics.IsFiniteOscillator Dynamics.conwayLife p12TrivialConfig 12 := by
  rw [p12TrivialConfig_def]
  exact isFiniteOscillator_decodeBitboard_of_check (gs := p12TrivialTrace) rfl

private lemma p12TrivialTrace_chain :
    checkChain (2 ^ 14) (Dynamics.interiorMask 14 14) p12TrivialBitboard p12TrivialTrace = true :=
  rfl

private def p12TrivialOrbit : List ℕ :=
  p12TrivialBitboard :: p12TrivialTrace.dropLast

private lemma p12TrivialOrbit_diffMask_and :
    Dynamics.bitboardDiffMask p12TrivialOrbit 3 &&&
      Dynamics.bitboardDiffMask p12TrivialOrbit 4 = 0 := by
  decide

private lemma p12TrivialOrbit_getElem_eq_getD {k : ℕ}
    (hk : k < p12TrivialOrbit.length) :
    p12TrivialOrbit[k] = p12TrivialOrbit.getD k 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

private lemma p12Trivial_bit_period3_or_4 (i : ℕ) :
    (∀ r : Fin 12,
      (p12TrivialOrbit.getD ((r.1 + 3) % 12) 0).testBit i =
        (p12TrivialOrbit.getD r.1 0).testBit i) ∨
    (∀ r : Fin 12,
      (p12TrivialOrbit.getD ((r.1 + 4) % 12) 0).testBit i =
        (p12TrivialOrbit.getD r.1 0).testBit i) := by
  have hlen : p12TrivialOrbit.length = 12 := rfl
  have hbit :
      ((Dynamics.bitboardDiffMask p12TrivialOrbit 3).testBit i &&
        (Dynamics.bitboardDiffMask p12TrivialOrbit 4).testBit i) = false := by
    rw [← Nat.testBit_and, p12TrivialOrbit_diffMask_and, Nat.zero_testBit]
  rw [Bool.and_eq_false_iff] at hbit
  rcases hbit with h3 | h4
  · left
    intro r
    by_contra hne
    have hr : r.1 < p12TrivialOrbit.length := by rw [hlen]; exact r.2
    have hrm : (r.1 + 3) % p12TrivialOrbit.length < p12TrivialOrbit.length :=
      Nat.mod_lt _ (by omega)
    have htrue : (Dynamics.bitboardDiffMask p12TrivialOrbit 3).testBit i = true := by
      refine (Dynamics.testBit_bitboardDiffMask_iff p12TrivialOrbit 3 i).mpr ⟨r.1, hr, ?_⟩
      rw [p12TrivialOrbit_getElem_eq_getD hr, p12TrivialOrbit_getElem_eq_getD hrm, hlen]
      exact Ne.symm hne
    exact absurd (h3.symm.trans htrue) (by decide)
  · right
    intro r
    by_contra hne
    have hr : r.1 < p12TrivialOrbit.length := by rw [hlen]; exact r.2
    have hrm : (r.1 + 4) % p12TrivialOrbit.length < p12TrivialOrbit.length :=
      Nat.mod_lt _ (by omega)
    have htrue : (Dynamics.bitboardDiffMask p12TrivialOrbit 4).testBit i = true := by
      refine (Dynamics.testBit_bitboardDiffMask_iff p12TrivialOrbit 4 i).mpr ⟨r.1, hr, ?_⟩
      rw [p12TrivialOrbit_getElem_eq_getD hr, p12TrivialOrbit_getElem_eq_getD hrm, hlen]
      exact Ne.symm hne
    exact absurd (h4.symm.trans htrue) (by decide)

private lemma p12TrivialOrbit_getD_eq (k : ℕ) (hk : k < 12) :
    (p12TrivialBitboard :: p12TrivialTrace).getD k 0 = p12TrivialOrbit.getD k 0 := by
  have hk_orb : k < p12TrivialOrbit.length := by
    simpa [p12TrivialOrbit, p12TrivialTrace] using hk
  have hk_tr : k < (p12TrivialBitboard :: p12TrivialTrace).length := by
    simp [p12TrivialTrace]; omega
  rw [← p12TrivialOrbit_getElem_eq_getD hk_orb, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk_tr, Option.getD_some]
  cases k with
  | zero => rfl
  | succ j =>
    have hj : j < p12TrivialTrace.dropLast.length := by simp [p12TrivialTrace]; omega
    simp [p12TrivialOrbit, List.getElem_dropLast hj]

/-- No cell `c : ℤ × ℤ` of `p12TrivialConfig` oscillates with least period `12`: every cell inside
`[0, 14) × [0, 14)` repeats with period `3` or `4`, and every cell outside remains `false`. -/
theorem not_hasLeastPeriod_p12Trivial (c : ℤ × ℤ) :
    ¬ Dynamics.HasLeastPeriod (fun t ↦ (Dynamics.conwayLife^[t] p12TrivialConfig) c) 12 := by
  intro hlp
  have hmod : ∀ t : ℕ,
      Dynamics.conwayLife^[t] p12TrivialConfig =
        Dynamics.conwayLife^[t % 12] p12TrivialConfig := by
    intro t
    conv_lhs => rw [← Nat.mod_add_div t 12, Function.iterate_add_apply]
    rw [(isFiniteOscillator_p12Trivial.2.periodic.mul_const (t / 12)).eq]
  have hstep : ∀ k : ℕ, k < 12 →
      Dynamics.conwayLife^[k] p12TrivialConfig =
        Dynamics.decodeBitboard 14 14 (p12TrivialOrbit.getD k 0) := by
    intro k hk
    have hsafe := safeBitboardIter_getElem_of_checkChain p12TrivialTrace_chain (k := k)
      (by simp [p12TrivialTrace]; omega)
    have hiter := Dynamics.conwayLife_iterate_of_safeBitboardIter (W := 14) (H := 14)
      (by decide) (by decide) hsafe
    rw [← p12TrivialConfig_def] at hiter
    have hget : (p12TrivialBitboard :: p12TrivialTrace)[k]'(by
        simp [p12TrivialTrace]; omega) =
        (p12TrivialBitboard :: p12TrivialTrace).getD k 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
        simp [p12TrivialTrace]; omega), Option.getD_some]
    rw [hiter, hget, p12TrivialOrbit_getD_eq k hk]
  by_cases hc : 0 ≤ c.1 ∧ c.1 < 14 ∧ 0 ≤ c.2 ∧ c.2 < 14
  · let i := c.2.toNat * 14 + c.1.toNat
    have hbit : ∀ k : ℕ, k < 12 →
        (Dynamics.conwayLife^[k] p12TrivialConfig) c =
          (p12TrivialOrbit.getD k 0).testBit i :=
      fun k hk ↦ by
        rw [hstep k hk, Dynamics.decodeBitboard_apply_of_mem hc]
    rcases p12Trivial_bit_period3_or_4 i with h3 | h4
    · have hper3 : Function.Periodic (fun t ↦ (Dynamics.conwayLife^[t] p12TrivialConfig) c) 3 := by
        intro t
        dsimp only
        rw [hmod (t + 3), hmod t, hbit _ (Nat.mod_lt _ (by decide)),
          hbit _ (Nat.mod_lt _ (by decide)), Nat.add_mod]
        simpa [Nat.mod_eq_of_lt (by decide : 3 < 12)] using h3 ⟨t % 12, Nat.mod_lt t (by decide)⟩
      have hle := hlp.le_of_periodic (by decide : 0 < 3) hper3
      omega
    · have hper4 : Function.Periodic (fun t ↦ (Dynamics.conwayLife^[t] p12TrivialConfig) c) 4 := by
        intro t
        dsimp only
        rw [hmod (t + 4), hmod t, hbit _ (Nat.mod_lt _ (by decide)),
          hbit _ (Nat.mod_lt _ (by decide)), Nat.add_mod]
        simpa [Nat.mod_eq_of_lt (by decide : 4 < 12)] using h4 ⟨t % 12, Nat.mod_lt t (by decide)⟩
      have hle := hlp.le_of_periodic (by decide : 0 < 4) hper4
      omega
  · have hfalse : ∀ t : ℕ, (Dynamics.conwayLife^[t] p12TrivialConfig) c = false := by
      intro t
      rw [hmod t, hstep _ (Nat.mod_lt t (by decide)), Dynamics.decodeBitboard_apply_of_not_mem hc]
    have hper1 : Function.Periodic (fun t ↦ (Dynamics.conwayLife^[t] p12TrivialConfig) c) 1 := by
      intro t
      simp only [hfalse]
    have hle := hlp.le_of_periodic (by decide : 0 < 1) hper1
    omega

/-- `p12TrivialConfig` is not strictly volatile of period `12`, as no cell oscillates at the
full period `12`. -/
theorem not_isStrictlyVolatile_p12Trivial :
    ¬ Dynamics.IsStrictlyVolatile Dynamics.conwayLife p12TrivialConfig 12 := by
  intro ⟨_, hvol⟩
  rcases isFiniteOscillator_p12Trivial.2.nonempty with ⟨c, hc⟩
  exact not_hasLeastPeriod_p12Trivial c (hvol c ⟨0, by simpa using hc⟩)

private def p8VolatileTrace : List ℕ := [
    0x80140220110088044028010000000,
    0x801c03a011008805c038010000000,
    0x1c02002202500a4044004038000000,
    0x801802c07201500a804e034018010000,
    0x1800004404201500a8042022000018000,
    0x800002e00d00b0074000010000000,
    0x1801a0010080058018000000000,
    0x1c01c01c0038038038000000000
  ]

/-- `(p8) Figure eight` (`gallery8Config`) is strictly volatile of period `8`. -/
theorem isStrictlyVolatile_gallery8 :
    Dynamics.IsStrictlyVolatile Dynamics.conwayLife gallery8Config 8 := by
  rw [gallery8Config_def]
  exact isStrictlyVolatile_decodeBitboard_of_check (gs := p8VolatileTrace) rfl

private def p15VolatileTrace : List ℕ := [
    0x1fe005e801fe0000000000000000000,
    0x3f00102008040102003f000000000000000,
    0x78003f001fe00c0c01fe003f000780000000000,
    0xc00084004080201008040201004080084000c000000,
    0x408030301c0e03030040800000000000000,
    0xc0c048481212048480c0c00000000000000,
    0xc0c048483f3f048480c0c00000000000000,
    0xc0c084842121084840c0c00000000000000,
    0x484873f384848000000000000000000,
    0x4b481ede04b48000000000000000000,
    0x4b48321304b48000000000000000000,
    0xc48c3e1f0c48c000000000000000000,
    0x9864473889864000000000000000000,
    0x14a06925814a0000000000000000000,
    0x8400dec00840000000000000000000
  ]

/-- `(p15) Pentadecathlon` (`gallery15Config`) is strictly volatile of period `15`. -/
theorem isStrictlyVolatile_gallery15 :
    Dynamics.IsStrictlyVolatile Dynamics.conwayLife gallery15Config 15 := by
  rw [gallery15Config_def]
  exact isStrictlyVolatile_decodeBitboard_of_check (gs := p15VolatileTrace) rfl

/-- Initial `14 × 12` packed bitboard for `Rob's p16`. -/
def robsP16Bitboard : ℕ :=
  0x1220a8c10200d801600d007000000300000

/-- `Rob's p16` decoded onto `ℤ × ℤ → Bool`. -/
def robsP16Config : ℤ × ℤ → Bool :=
  Dynamics.decodeBitboard 14 12 robsP16Bitboard

/-- Definitional expansion of `robsP16Config`. -/
theorem robsP16Config_def :
    robsP16Config =
      Dynamics.decodeBitboard 14 12
        robsP16Bitboard := rfl

private def robsP16Trace : List ℕ := [
    0x1430b1c17000c4000011805801000000000,
    0x1450814119014002200b00cc00800000000,
    0xe1603a006006c00a806c01000000000,
    0x100047c1230100060000806c01800000000,
    0xe0e740b90300060005007401c00000000,
    0x10112078402602000e0004004001600200000,
    0x16207d412202800e0020001801400300000,
    0x1120c5410206c01a002c003800000300000,
    0x30a0e3403a08c0000062006800200000000,
    0x28a0a0426200a011003400cc00400000000,
    0x1a1c17001800d805400d800200000000,
    0x20f88312002001804000d800600000000,
    0x1c00b9c274003001802800b800e00000000,
    0x2001220878190001001c008000801a00100000,
    0x11a0af8112005001c001006000a00300000,
    0x1220a8c10200d801600d007000000300000
  ]

/-- `Rob's p16` is strictly volatile of period `16`. -/
theorem isStrictlyVolatile_robsP16 :
    Dynamics.IsStrictlyVolatile Dynamics.conwayLife robsP16Config 16 := by
  rw [robsP16Config_def]
  exact isStrictlyVolatile_decodeBitboard_of_check (gs := robsP16Trace) rfl

/-- Initial `10 × 10` packed bitboard for `(p2) phoenix`. -/
def p2VolatileBitboard : ℕ :=
  0x200a080019800105004000

/-- Strictly volatile period-`2` oscillator `(p2) phoenix` decoded onto `ℤ × ℤ → Bool`. -/
def p2VolatileConfig : ℤ × ℤ → Bool :=
  Dynamics.decodeBitboard 10 10 p2VolatileBitboard

/-- Definitional expansion of `p2VolatileConfig`. -/
theorem p2VolatileConfig_def :
    p2VolatileConfig =
      Dynamics.decodeBitboard 10 10
        p2VolatileBitboard := rfl

private def p2VolatileTrace : List ℕ := [
    0x1014004600062002808000,
    0x200a080019800105004000
  ]

/-- `(p2) phoenix` is strictly volatile of period `2`. -/
theorem isStrictlyVolatile_p2Volatile :
    Dynamics.IsStrictlyVolatile Dynamics.conwayLife p2VolatileConfig 2 := by
  rw [p2VolatileConfig_def]
  exact isStrictlyVolatile_decodeBitboard_of_check (gs := p2VolatileTrace) rfl

/-- Initial `19 × 16` packed bitboard for `statorless p5`. -/
def p5VolatileBitboard : ℕ :=
  0x20020c0061000433b986c1b04c64088881111026320d83619dcc2000860030400400000

/-- Strictly volatile period-`5` oscillator `statorless p5` decoded onto `ℤ × ℤ → Bool`. -/
def p5VolatileConfig : ℤ × ℤ → Bool :=
  Dynamics.decodeBitboard 19 16 p5VolatileBitboard

/-- Definitional expansion of `p5VolatileConfig`. -/
theorem p5VolatileConfig_def :
    p5VolatileConfig =
      Dynamics.decodeBitboard 19 16
        p5VolatileBitboard := rfl

private def p5VolatileTrace : List ℕ := [
    0x60030c006208824f1e40948054541cd9c39b382a2a01290278f24110460030c00600000,
    0x6003140052e8ba0db6001400d45602020040406a2b0028006db05d174a0028c00600000,
    0x6003100010ada815b50294a0282802020040401414052940ada815b5080008c00600000,
    0x40010600c10d8434058294a02828070700e0e01414052941a02c21b0830060800200000,
    0x20020c0061000433b986c1b04c64088881111026320d83619dcc2000860030400400000
  ]

/-- `statorless p5` is strictly volatile of period `5`. -/
theorem isStrictlyVolatile_p5Volatile :
    Dynamics.IsStrictlyVolatile Dynamics.conwayLife p5VolatileConfig 5 := by
  rw [p5VolatileConfig_def]
  exact isStrictlyVolatile_decodeBitboard_of_check (gs := p5VolatileTrace) rfl

private def p14TumblerTrace : List ℕ := [
    0x1b0000280506ac63000000,
    0x360000506ace3800000,
    0x6c0884a4a2882000,
    0x6c18c1b0a2882000,
    0xee1040a036082000,
    0x220c61540a036044000,
    0x630aa1540a03606c000,
    0x631ab0500a00006c000,
    0xe39ab05000036000000,
    0x208a29290881b000000000,
    0x208a286c18c1b000000000,
    0x208360281043b800000000,
    0x1103602815431822000000,
    0x1b0360281542a863000000
  ]

private lemma p14TumblerTrace_chain :
    checkChain (2 ^ 11) (Dynamics.interiorMask 11 9) gallery14Bitboard p14TumblerTrace = true :=
  rfl

private lemma p14Tumbler_cell_period7_check :
    ∀ r : Fin 14,
      ((gallery14Bitboard :: p14TumblerTrace).getD ((r.1 + 7) % 14) 0).testBit 46 =
        ((gallery14Bitboard :: p14TumblerTrace).getD r.1 0).testBit 46 := by
  decide

/-- Disproof of strict volatility for `(p14) Tumbler`: cell `(2, 4)` of `gallery14Config` is live
at `t = 0` and repeats every `7` generations, so `gallery14Config` is not strictly volatile of
period `14`. -/
theorem not_isStrictlyVolatile_gallery14 :
    ¬ Dynamics.IsStrictlyVolatile Dynamics.conwayLife gallery14Config 14 := by
  intro ⟨_, hvol⟩
  have hlive : gallery14Config (2, 4) = true := by
    rw [gallery14Config_def]
    decide
  have hstep : ∀ k : ℕ, k < 14 →
      (Dynamics.conwayLife^[k] gallery14Config) (2, 4) =
        ((gallery14Bitboard :: p14TumblerTrace).getD k 0).testBit 46 := by
    intro k hk
    have hsafe := safeBitboardIter_getElem_of_checkChain p14TumblerTrace_chain (k := k)
      (by simp [p14TumblerTrace]; omega)
    have hiter := Dynamics.conwayLife_iterate_of_safeBitboardIter (W := 11) (H := 9)
      (by decide) (by decide) hsafe
    rw [← gallery14Config_def] at hiter
    rw [hiter, Dynamics.decodeBitboard_apply_of_mem (by omega)]
    have hget : (gallery14Bitboard :: p14TumblerTrace)[k]'(by
        simp [p14TumblerTrace]; omega) = (gallery14Bitboard :: p14TumblerTrace).getD k 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
        simp [p14TumblerTrace]; omega), Option.getD_some]
    rw [hget]
    rfl
  have hmod : ∀ t : ℕ,
      Dynamics.conwayLife^[t] gallery14Config =
        Dynamics.conwayLife^[t % 14] gallery14Config := by
    intro t
    conv_lhs => rw [← Nat.mod_add_div t 14, Function.iterate_add_apply]
    rw [(isFiniteOscillator_gallery14.2.periodic.mul_const (t / 14)).eq]
  have hper7 : ∀ t : ℕ,
      (Dynamics.conwayLife^[t + 7] gallery14Config) (2, 4) =
        (Dynamics.conwayLife^[t] gallery14Config) (2, 4) := by
    intro t
    rw [hmod (t + 7), hmod t, hstep _ (Nat.mod_lt _ (by decide)),
      hstep _ (Nat.mod_lt _ (by decide)), Nat.add_mod]
    simpa [Nat.mod_eq_of_lt (by decide : 7 < 14)] using
      p14Tumbler_cell_period7_check ⟨t % 14, Nat.mod_lt t (by decide)⟩
  have hle := (hvol (2, 4) ⟨0, by simpa using hlive⟩).le_of_periodic (by decide : 0 < 7) hper7
  omega

private lemma p14Tumbler_all_period7_check :
    ([(2, 4), (3, 4), (4, 4), (6, 4), (7, 4), (8, 4)] : List (ℤ × ℤ)).all (fun c ↦
      let b := c.2.toNat * 11 + c.1.toNat
      (List.range 14).any (fun k ↦ ((gallery14Bitboard :: p14TumblerTrace).getD k 0).testBit b) &&
      (List.range 14).all (fun r ↦
        ((gallery14Bitboard :: p14TumblerTrace).getD ((r + 7) % 14) 0).testBit b ==
          ((gallery14Bitboard :: p14TumblerTrace).getD r 0).testBit b)) = true := by
  decide

/-- All six cells `(2, 4)`, `(3, 4)`, `(4, 4)`, `(6, 4)`, `(7, 4)`, and `(8, 4)` of `(p14) Tumbler`
become live during its `14`-generation orbit and repeat every `7` generations. -/
theorem gallery14_period7_cells :
    ∀ c ∈ ([(2, 4), (3, 4), (4, 4), (6, 4), (7, 4), (8, 4)] : List (ℤ × ℤ)),
      (∃ t : ℕ, (Dynamics.conwayLife^[t] gallery14Config) c = true) ∧
      (∀ t : ℕ, (Dynamics.conwayLife^[t + 7] gallery14Config) c =
        (Dynamics.conwayLife^[t] gallery14Config) c) := by
  intro c hc
  have hchk := List.all_eq_true.mp p14Tumbler_all_period7_check c hc
  dsimp only at hchk
  rw [Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨k₀, hk₀, hlive0⟩, hper_chk⟩
  rw [List.mem_range] at hk₀
  have hbox : 0 ≤ c.1 ∧ c.1 < 11 ∧ 0 ≤ c.2 ∧ c.2 < 9 := by
    rcases (by simpa using hc : c = (2, 4) ∨ c = (3, 4) ∨ c = (4, 4) ∨
      c = (6, 4) ∨ c = (7, 4) ∨ c = (8, 4)) with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hstep : ∀ k : ℕ, k < 14 →
      (Dynamics.conwayLife^[k] gallery14Config) c =
        ((gallery14Bitboard :: p14TumblerTrace).getD k 0).testBit
          (c.2.toNat * 11 + c.1.toNat) := by
    intro k hk
    have hsafe := safeBitboardIter_getElem_of_checkChain p14TumblerTrace_chain (k := k)
      (by simp [p14TumblerTrace]; omega)
    have hiter := Dynamics.conwayLife_iterate_of_safeBitboardIter (W := 11) (H := 9)
      (by decide) (by decide) hsafe
    rw [← gallery14Config_def] at hiter
    rw [hiter, Dynamics.decodeBitboard_apply_of_mem hbox]
    have hget : (gallery14Bitboard :: p14TumblerTrace)[k]'(by
        simp [p14TumblerTrace]; omega) = (gallery14Bitboard :: p14TumblerTrace).getD k 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
        simp [p14TumblerTrace]; omega), Option.getD_some]
    rw [hget]
  refine ⟨⟨k₀, (hstep k₀ hk₀).trans hlive0⟩, fun t ↦ ?_⟩
  have hmod : ∀ s : ℕ,
      Dynamics.conwayLife^[s] gallery14Config =
        Dynamics.conwayLife^[s % 14] gallery14Config := by
    intro s
    conv_lhs => rw [← Nat.mod_add_div s 14, Function.iterate_add_apply]
    rw [(isFiniteOscillator_gallery14.2.periodic.mul_const (s / 14)).eq]
  rw [hmod (t + 7), hmod t, hstep _ (Nat.mod_lt _ (by decide)),
    hstep _ (Nat.mod_lt _ (by decide)), Nat.add_mod]
  have hr := hper_chk (t % 14) (List.mem_range.mpr (Nat.mod_lt t (by decide)))
  simpa [Nat.mod_eq_of_lt (by decide : 7 < 14)] using beq_iff_eq.mp hr

end Papers.arxiv_2312_02799
