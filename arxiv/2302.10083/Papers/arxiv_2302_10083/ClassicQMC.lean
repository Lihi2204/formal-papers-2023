module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Udovenko, "DenseQMC: an efficient
   bit-slice implementation of the Quine-McCluskey algorithm", arXiv:2302.10083,
   https://arxiv.org/abs/2302.10083. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10083.Defs
public import Mathlib.Data.Finset.Prod
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classic Quine-McCluskey Algorithm, Proposition 1, and SparseQMC Properties

Formalizes Section 3 (, Algorithm 1 , Proposition 1
`main.tex:536-567`, and Wegener's neighbor bound `main.tex:572`) and the mathematical properties
of Section 5 (, `main.tex:914-925`) of `arXiv:2302.10083`.

## Main definitions

* `qmcLevel`, `qmcRedundant`, `qmcPrimeLevel`, `qmcOutput`: levels `L_w`, redundant sets `R`,
  pruned levels `L'_w`, and output set `S = ⋃_{w=0}^n L'_w` of Algorithm 1.
* `qmcGroup`: grouped subset `L_{w, u}` of `L_w` with exactly `u` ones (`main.tex:529`).
* `encode2Bit`: the 2-bit-per-symbol injective encoding `Σ^n ↪ Fin (4^n)` (`main.tex:915-918`).

## Main results

* `mem_qmcLevel_iff`, `mem_qmcPrimeLevel_iff`, `mem_qmcOutput_iff`: complete correctness of
  Algorithm 1.
* `card_qmcGroup_constTrue`: exact trinomial cardinality `|L_{w, u}| = C(n, w) · C(n - w, u)`
  for the constant-1 Boolean function.
* `trinomial_central_theta`: Stirling-based two-sided bound `(3m)! / (m!)^3 = Θ(3^{3m} / m)`.
* `prop1_inefficient_heuristic_sharp`, `prop1_inefficient_heuristic`: **Proposition 1**
  (`main.tex:536-543`), establishing both the sharp `Ω(9^n / n^2)` bound and the paper's
  `Ω(6^n / n^3)` bound on `|L_{w-1, u} × L_{w-1, u+1}|` for the constant-1 family.
* `card_compatible_left_le`: Wegener's `≤ n` neighbor bound (`main.tex:572`).
* `existsUnique_firstWildcard_merge`: unique first-wildcard merge pair for avoiding duplicate
  implicant generation in SparseQMC (`main.tex:923`).
-/

public section

namespace Papers.arxiv_2302_10083

/-! ### Section 3: Algorithm 1 -/

/-- Level `L_w ⊆ Σ^n` computed by Algorithm 1 (, `main.tex:501-515`):
`L_0` is the embedded support of `f`, and `L_{w+1}` consists of all combinations `s + t` of
compatible pairs `s, t ∈ L_w`. -/
@[expose]
def qmcLevel {n : ℕ} (f : Cslib.BooleanFunction n) : ℕ → Finset (Minterm n)
  | 0 => Finset.univ.filter fun s ↦ ∃ x : Cslib.BitString n, s = Minterm.ofBitString x ∧ f x = true
  | w + 1 =>
      let prev := qmcLevel f w
      Finset.univ.filter fun u ↦
        ∃ (i : Fin n) (s t : Minterm n),
          s ∈ prev ∧ t ∈ prev ∧ Minterm.CompatibleAt i s t ∧ Minterm.combineAt i s = u

/-- The set `R` of minterms in `L_w` that participate in a compatible merge pair at step `w + 1`
(Algorithm 1 lines 503–515, `main.tex:503-515`). -/
@[expose]
def qmcRedundant {n : ℕ} (f : Cslib.BooleanFunction n) (w : ℕ) : Finset (Minterm n) :=
  let prev := qmcLevel f w
  Finset.univ.filter fun r ↦
    ∃ (i : Fin n) (s t : Minterm n),
      s ∈ prev ∧ t ∈ prev ∧ Minterm.CompatibleAt i s t ∧ (r = s ∨ r = t)

/-- Pruned level `L'_w = L_w \ R` of non-redundant implicants of weight `w` (Algorithm 1 lines
516 and 518, `main.tex:516-518`). -/
@[expose]
def qmcPrimeLevel {n : ℕ} (f : Cslib.BooleanFunction n) (w : ℕ) : Finset (Minterm n) :=
  qmcLevel f w \ qmcRedundant f w

/-- Output `S = ⋃_{w=0}^n L'_w` of Algorithm 1 (, `main.tex:519`). -/
@[expose]
def qmcOutput {n : ℕ} (f : Cslib.BooleanFunction n) : Finset (Minterm n) :=
  (Finset.range (n + 1)).biUnion (qmcPrimeLevel f)

/-- Correctness of the levels `L_w` in Algorithm 1: `u ∈ L_w` iff `u` has weight `w` and is an
implicant of `f`. -/
theorem mem_qmcLevel_iff {n : ℕ} (f : Cslib.BooleanFunction n) (w : ℕ) (u : Minterm n) :
    u ∈ qmcLevel f w ↔ u.weight = w ∧ IsImplicant f u := by
  induction w generalizing u with
  | zero =>
    simp only [qmcLevel, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl, hfx⟩
      exact ⟨Minterm.weight_ofBitString x, (isImplicant_ofBitString_iff f x).mpr hfx⟩
    · rintro ⟨hw, himp⟩
      obtain ⟨x, rfl⟩ := (Minterm.weight_eq_zero_iff_exists_ofBitString u).mp hw
      exact ⟨x, rfl, (isImplicant_ofBitString_iff f x).mp himp⟩
  | succ w ih =>
    simp only [qmcLevel, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, s, t, hs, ht, hcomp, rfl⟩
      obtain ⟨hsw, hsi⟩ := (ih s).mp hs
      obtain ⟨_, hti⟩ := (ih t).mp ht
      exact ⟨by rw [hcomp.weight_combineAt, hsw], hsi.combineAt hcomp hti⟩
    · rintro ⟨hw, himp⟩
      obtain ⟨i, s, t, hcomp, hcomb, hsi, hti, hsw, htw⟩ :=
        exists_compatibleAt_of_isImplicant_weight_pos himp (by omega)
      refine ⟨i, s, t, (ih s).mpr ⟨by omega, hsi⟩, (ih t).mpr ⟨by omega, hti⟩, hcomp, hcomb⟩

/-- Correctness of the redundant set `R` at level `w` in Algorithm 1: `r ∈ qmcRedundant f w` iff
`r` is a redundant implicant of `f` of weight `w`. -/
theorem mem_qmcRedundant_iff {n : ℕ} (f : Cslib.BooleanFunction n) (w : ℕ) (r : Minterm n) :
    r ∈ qmcRedundant f w ↔ r.weight = w ∧ IsRedundantImplicant f r := by
  simp only [qmcRedundant, Finset.mem_filter, Finset.mem_univ, true_and, mem_qmcLevel_iff]
  constructor
  · rintro ⟨i, s, t, ⟨hsw, hsi⟩, ⟨htw, hti⟩, hcomp, rfl | rfl⟩
    · refine ⟨hsw, hsi, Minterm.combineAt i r,
        Minterm.properDivisor_update_star r (by rw [hcomp.1]; decide), hsi.combineAt hcomp hti⟩
    · have hcomb : Minterm.combineAt i s = Minterm.combineAt i r := hcomp.combineAt_eq_right
      refine ⟨htw, hti, Minterm.combineAt i r,
        Minterm.properDivisor_update_star r (by rw [hcomp.2.1]; decide),
        hcomb ▸ hsi.combineAt hcomp hti⟩
  · rintro ⟨hrw, hri, u, hprop, hu⟩
    obtain ⟨i, hui, hri_ne⟩ := Minterm.properDivisor_exists_coord hprop
    have hstar : IsImplicant f (Function.update r i .star) :=
      hu.of_divides (Minterm.divides_of_properDivisor_update_star hprop.1 hui)
    have hsplit := (isImplicant_iff_update_zero_and_one f (Function.update r i .star)
      (Function.update_self i .star r)).mp hstar
    have h0 : Function.update (Function.update r i .star) i .zero = Function.update r i .zero :=
      Function.update_idem ..
    have h1 : Function.update (Function.update r i .star) i .one = Function.update r i .one :=
      Function.update_idem ..
    rw [h0, h1] at hsplit
    have hcomp : Minterm.CompatibleAt i (Function.update r i .zero) (Function.update r i .one) :=
      ⟨by simp, by simp, fun j hj ↦ by simp [Function.update_of_ne hj]⟩
    have hw_star : Minterm.weight (Function.update r i .star) = w + 1 := by
      rw [Minterm.weight_update_star r hri_ne, hrw]
    have hw0 : Minterm.weight (Function.update r i .zero) = w := by
      have := Minterm.weight_update_of_star (Function.update r i .star) (i := i) (by simp)
        (a := .zero) (by decide)
      rw [h0, hw_star] at this
      omega
    have hw1 : Minterm.weight (Function.update r i .one) = w := by
      have := Minterm.weight_update_of_star (Function.update r i .star) (i := i) (by simp)
        (a := .one) (by decide)
      rw [h1, hw_star] at this
      omega
    refine ⟨i, Function.update r i .zero, Function.update r i .one,
      ⟨hw0, hsplit.1⟩, ⟨hw1, hsplit.2⟩, hcomp, ?_⟩
    cases hri_val : r i with
    | zero =>
      left
      funext j
      by_cases hji : j = i
      · subst hji; simp [hri_val]
      · simp [Function.update_of_ne hji]
    | one =>
      right
      funext j
      by_cases hji : j = i
      · subst hji; simp [hri_val]
      · simp [Function.update_of_ne hji]
    | star => exact absurd hri_val hri_ne

/-- At top weight `w = n`, no minterm is redundant (`L'_n = L_n`, Algorithm 1 line 518). -/
theorem qmcPrimeLevel_top {n : ℕ} (f : Cslib.BooleanFunction n) :
    qmcPrimeLevel f n = qmcLevel f n := by
  ext s
  simp only [qmcPrimeLevel, Finset.mem_sdiff, mem_qmcLevel_iff, mem_qmcRedundant_iff,
    and_iff_left_iff_imp, not_and]
  rintro ⟨hsw, _⟩ _ ⟨_, u, hprop, _⟩
  obtain ⟨i, _, hsi⟩ := Minterm.properDivisor_exists_coord hprop
  have hdeg : 0 < s.degree := Minterm.degree_pos_of_ne_star hsi
  have hsum := Minterm.weight_add_degree s
  omega

/-- Correctness of the pruned levels `L'_w` in Algorithm 1: `u ∈ L'_w` iff `u` has weight `w` and
is a prime implicant of `f`. -/
theorem mem_qmcPrimeLevel_iff {n : ℕ} (f : Cslib.BooleanFunction n) (w : ℕ) (u : Minterm n) :
    u ∈ qmcPrimeLevel f w ↔ u.weight = w ∧ IsPrimeImplicant f u := by
  simp only [qmcPrimeLevel, Finset.mem_sdiff, mem_qmcLevel_iff, mem_qmcRedundant_iff]
  constructor
  · rintro ⟨⟨hw, himp⟩, hnotred⟩
    refine ⟨hw, himp, fun v hprop hv ↦ hnotred ⟨hw, himp, v, hprop, hv⟩⟩
  · rintro ⟨hw, himp, hprime⟩
    refine ⟨⟨hw, himp⟩, ?_⟩
    rintro ⟨_, _, v, hprop, hv⟩
    exact hprime v hprop hv

/-- **Correctness of Algorithm 1** (, `main.tex:492-521`): `qmcOutput f` equals
the exact set of prime implicants of `f`. -/
theorem mem_qmcOutput_iff {n : ℕ} (f : Cslib.BooleanFunction n) (u : Minterm n) :
    u ∈ qmcOutput f ↔ IsPrimeImplicant f u := by
  simp only [qmcOutput, Finset.mem_biUnion, Finset.mem_range, mem_qmcPrimeLevel_iff]
  constructor
  · rintro ⟨_, _, _, hp⟩
    exact hp
  · intro hp
    exact ⟨u.weight, Nat.lt_succ_of_le (Minterm.weight_le u), rfl, hp⟩

/-! ### Grouping `L_{w, u}` and Proposition 1 (`main.tex:528-567`) -/

/-- The subset `L_{w, u}` of strings in `L_w` having exactly `u` ones (`main.tex:529`). -/
@[expose]
def qmcGroup {n : ℕ} (f : Cslib.BooleanFunction n) (w u : ℕ) : Finset (Minterm n) :=
  (qmcLevel f w).filter fun s ↦ s.onesCount = u

/-- Every compatible pair `(s, t)` in `L_{w-1}` belongs to `L_{w-1, u} × L_{w-1, u+1}` for
`u = s.onesCount` (`main.tex:529-533`). -/
theorem compatible_mem_qmcGroup {n : ℕ} {f : Cslib.BooleanFunction n} {w : ℕ}
    {s t : Minterm n} (hs : s ∈ qmcLevel f w) (ht : t ∈ qmcLevel f w)
    (hcomp : Minterm.Compatible s t) :
    ∃ u : ℕ, u + 1 ≤ n - w ∧ s ∈ qmcGroup f w u ∧ t ∈ qmcGroup f w (u + 1) := by
  obtain ⟨i, hci⟩ := hcomp
  refine ⟨s.onesCount, ?_, ?_, ?_⟩
  · have hsw := ((mem_qmcLevel_iff f w s).mp hs).1
    have htw := ((mem_qmcLevel_iff f w t).mp ht).1
    have hsum := Minterm.zerosCount_add_onesCount_add_weight t
    have hones := hci.onesCount_eq
    omega
  · simp [qmcGroup, hs]
  · simp [qmcGroup, ht, hci.onesCount_eq]

/-- The constant-`1` Boolean function `f(x) = 1` on `n` variables (`main.tex:545`). -/
@[expose]
def constTrue (n : ℕ) : Cslib.BooleanFunction n := fun _ ↦ true

/-- Every minterm is an implicant of `constTrue n`. -/
theorem isImplicant_constTrue {n : ℕ} (s : Minterm n) : IsImplicant (constTrue n) s :=
  fun _ _ ↦ rfl

/-- Exact cardinality of `L_{w, u}` for `constTrue n`: it equals `C(n, w) · C(n - w, u)`. -/
theorem card_qmcGroup_constTrue (n w u : ℕ) :
    (qmcGroup (constTrue n) w u).card = n.choose w * (n - w).choose u := by
  have hset : qmcGroup (constTrue n) w u =
      Finset.univ.filter fun s : Minterm n ↦ s.weight = w ∧ s.onesCount = u := by
    ext s
    simp [qmcGroup, mem_qmcLevel_iff, isImplicant_constTrue]
  rw [hset]
  let P : Finset (Finset (Fin n) × Finset (Fin n)) :=
    (Finset.powersetCard w (Finset.univ : Finset (Fin n))).biUnion fun W ↦
      (Finset.powersetCard u (Finset.univ \ W)).map
        ⟨fun O ↦ (W, O), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hcardP : P.card = n.choose w * (n - w).choose u := by
    rw [Finset.card_biUnion]
    · have hsum : ∑ W ∈ Finset.powersetCard w (Finset.univ : Finset (Fin n)),
          ((Finset.powersetCard u (Finset.univ \ W)).map
            ⟨fun O ↦ (W, O), fun _ _ h ↦ (Prod.mk.inj h).2⟩).card =
          ∑ _W ∈ Finset.powersetCard w (Finset.univ : Finset (Fin n)), (n - w).choose u := by
        refine Finset.sum_congr rfl fun W hW ↦ ?_
        rw [Finset.card_map, Finset.card_powersetCard]
        have hsdiff : (Finset.univ \ W).card = n - w := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W)
          rw [Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp hW).2] at h1
          omega
        rw [hsdiff]
      rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    · intro W₁ _ W₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, h2⟩ := hp2
      exact hne (Prod.mk.inj h2).1.symm
  rw [← hcardP]
  refine Finset.card_bij
    (fun s _ ↦ (Finset.univ.filter (fun i ↦ s i = .star),
      Finset.univ.filter (fun i ↦ s i = .one))) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    simp only [P, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_map]
    refine ⟨Finset.univ.filter (fun i ↦ s i = .star), hs.1,
      Finset.univ.filter (fun i ↦ s i = .one), ⟨?_, hs.2⟩, rfl⟩
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, hi]
    decide
  · intro s₁ _ s₂ _ h
    have hstar : (Finset.univ.filter fun i ↦ s₁ i = .star) =
        (Finset.univ.filter fun i ↦ s₂ i = .star) := (Prod.mk.inj h).1
    have hone : (Finset.univ.filter fun i ↦ s₁ i = .one) =
        (Finset.univ.filter fun i ↦ s₂ i = .one) := (Prod.mk.inj h).2
    funext i
    have hs : s₁ i = .star ↔ s₂ i = .star := by
      have := Finset.ext_iff.mp hstar i
      simpa using this
    have ho : s₁ i = .one ↔ s₂ i = .one := by
      have := Finset.ext_iff.mp hone i
      simpa using this
    cases h1 : s₁ i <;> cases h2 : s₂ i <;> simp_all
  · intro p hp
    simp only [P, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_map] at hp
    obtain ⟨W, hW, O, ⟨hOsub, hOcard⟩, rfl⟩ := hp
    let s : Minterm n := fun i ↦ if i ∈ W then .star else if i ∈ O then .one else .zero
    have hdisj : ∀ i ∈ O, i ∉ W := fun i hi ↦ (Finset.mem_sdiff.mp (hOsub hi)).2
    have hfW : (Finset.univ.filter fun i ↦ s i = .star) = W := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, s]
      by_cases hi : i ∈ W
      · simp [hi]
      · by_cases ho : i ∈ O <;> simp [hi, ho]
    have hfO : (Finset.univ.filter fun i ↦ s i = .one) = O := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, s]
      by_cases hi : i ∈ W
      · simp only [hi, ↓reduceIte]
        exact ⟨fun h ↦ absurd h (by decide), fun ho ↦ absurd hi (hdisj i ho)⟩
      · by_cases ho : i ∈ O <;> simp [hi, ho]
    refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hfW hfO⟩
    exact ⟨by rw [Minterm.weight_eq_card_filter_star, hfW, hW],
      by rw [Minterm.onesCount_eq_card_filter_one, hfO, hOcard]⟩

/-- Trinomial factorial identity: `C(n, w) · C(n - w, u) · w! · u! · (n - w - u)! = n!`. -/
theorem trinomial_mul_factorial {n w u : ℕ} (h : w + u ≤ n) :
    n.choose w * (n - w).choose u * (w.factorial * u.factorial * (n - w - u).factorial) =
      n.factorial := by
  have h1 : n.choose w * (w.factorial * (n - w).factorial) = n.factorial := by
    rw [← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have h2 : (n - w).choose u * (u.factorial * (n - w - u).factorial) = (n - w).factorial := by
    rw [← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial (by omega)
  calc
    n.choose w * (n - w).choose u * (w.factorial * u.factorial * (n - w - u).factorial)
      = n.choose w * (w.factorial * ((n - w).choose u * (u.factorial * (n - w - u).factorial))) :=
        by ring
    _ = n.choose w * (w.factorial * (n - w).factorial) := by rw [h2]
    _ = n.factorial := h1

/-- Exact ratio between `|L_{m, m-1}|` and `|L_{m, m}|` for `constTrue (3 * m)` (`m ≥ 1`):
`(m + 1) · |L_{m, m-1}| = m · |L_{m, m}|` (sharpening `|L_{m, m-1}| ≥ |L_{m, m}| / (m + 1)` in
`main.tex:561`). -/
theorem card_qmcGroup_constTrue_ratio {m : ℕ} (hm : 1 ≤ m) :
    (m + 1) * (qmcGroup (constTrue (3 * m)) m (m - 1)).card =
      m * (qmcGroup (constTrue (3 * m)) m m).card := by
  rw [card_qmcGroup_constTrue, card_qmcGroup_constTrue]
  have hsub1 : 3 * m - m = 2 * m := by omega
  rw [hsub1]
  have hchoose : (m + 1) * (2 * m).choose (m - 1) = m * (2 * m).choose m := by
    have hmul : (m + 1) * (2 * m).choose (m - 1) *
        ((m - 1).factorial * (m + 1).factorial) =
        m * (2 * m).choose m * ((m - 1).factorial * (m + 1).factorial) := by
      have hA : (2 * m).choose (m - 1) * (m - 1).factorial * (m + 1).factorial =
          (2 * m).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m - 1) (by omega)
        have heq : 2 * m - (m - 1) = m + 1 := by omega
        rw [heq] at this
        exact this
      have hB : (2 * m).choose m * m.factorial * m.factorial = (2 * m).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega)
        have heq : 2 * m - m = m := by omega
        rw [heq] at this
        exact this
      have hfm : m.factorial = m * (m - 1).factorial := by
        cases m with
        | zero => omega
        | succ k => simp [Nat.factorial_succ]
      have hfp : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
      calc
        (m + 1) * (2 * m).choose (m - 1) * ((m - 1).factorial * (m + 1).factorial)
          = (m + 1) * ((2 * m).choose (m - 1) * (m - 1).factorial * (m + 1).factorial) := by ring
        _ = (m + 1) * (2 * m).factorial := by rw [hA]
        _ = (m + 1) * ((2 * m).choose m * m.factorial * m.factorial) := by rw [← hB]
        _ = m * (2 * m).choose m * ((m - 1).factorial * (m + 1).factorial) := by
          rw [hfp, hfm]
          ring
    have hpos : 0 < (m - 1).factorial * (m + 1).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  calc
    (m + 1) * ((3 * m).choose m * (2 * m).choose (m - 1))
      = (3 * m).choose m * ((m + 1) * (2 * m).choose (m - 1)) := by ring
    _ = (3 * m).choose m * (m * (2 * m).choose m) := by rw [hchoose]
    _ = m * ((3 * m).choose m * (2 * m).choose m) := by ring

/-- Algebraic Stirling identity for the central trinomial coefficient (`main.tex:549-559`). -/
private theorem trinomial_stirling_eq {m : ℕ} (hm : 1 ≤ m) :
    ((qmcGroup (constTrue (3 * m)) m m).card : ℝ) =
      (Stirling.stirlingSeq (3 * m) / (Stirling.stirlingSeq m) ^ 3) *
        (Real.sqrt 3 / 2) * ((3 : ℝ) ^ (3 * m) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h3m_pos : (0 : ℝ) < 3 * m := by positivity
  have hm_ne : m ≠ 0 := by omega
  have h3m_ne : 3 * m ≠ 0 := by omega
  have hst_m : 0 < Stirling.stirlingSeq m :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr Real.pi_pos) (Stirling.sqrt_pi_le_stirlingSeq hm_ne)
  have hfact_eq (k : ℕ) (hk : 1 ≤ k) :
      (k.factorial : ℝ) =
        Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hden : Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k ≠ 0 := by positivity
    unfold Stirling.stirlingSeq
    field_simp [hden]
  have htri_nat : (qmcGroup (constTrue (3 * m)) m m).card * (m.factorial ^ 3) =
      (3 * m).factorial := by
    rw [card_qmcGroup_constTrue]
    have h := trinomial_mul_factorial (n := 3 * m) (w := m) (u := m) (by omega)
    have hsub : 3 * m - m - m = m := by omega
    rw [hsub] at h
    convert h using 1
    ring
  have htri_real : ((qmcGroup (constTrue (3 * m)) m m).card : ℝ) * (m.factorial : ℝ) ^ 3 =
      ((3 * m).factorial : ℝ) := by
    exact_mod_cast htri_nat
  have hcard : ((qmcGroup (constTrue (3 * m)) m m).card : ℝ) =
      ((3 * m).factorial : ℝ) / (m.factorial : ℝ) ^ 3 := by
    have hfpos : (m.factorial : ℝ) ^ 3 ≠ 0 := by positivity
    exact eq_div_of_mul_eq hfpos htri_real
  rw [hcard, hfact_eq (3 * m) (by omega), hfact_eq m hm]
  have hpow3 : (((3 * m : ℕ) : ℝ) / Real.exp 1) ^ (3 * m) =
      (3 : ℝ) ^ (3 * m) * ((m : ℝ) / Real.exp 1) ^ (3 * m) := by
    push_cast
    rw [mul_div_assoc, mul_pow]
  have hpow_m : (((m : ℝ) / Real.exp 1) ^ m) ^ 3 = ((m : ℝ) / Real.exp 1) ^ (3 * m) := by
    rw [← pow_mul, mul_comm]
  have hsqrt_num : Real.sqrt (2 * ((3 * m : ℕ) : ℝ)) = Real.sqrt 3 * Real.sqrt (2 * (m : ℝ)) := by
    push_cast
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  have hsqrt_sq : Real.sqrt (2 * (m : ℝ)) ^ 2 = 2 * (m : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hsqrt_cube : Real.sqrt (2 * (m : ℝ)) ^ 3 = (2 * (m : ℝ)) * Real.sqrt (2 * (m : ℝ)) := by
    rw [pow_succ, hsqrt_sq]
  rw [hpow3, mul_pow, mul_pow, hpow_m, hsqrt_num, hsqrt_cube]
  have hme_ne : ((m : ℝ) / Real.exp 1) ^ (3 * m) ≠ 0 := by positivity
  have hsm_ne : Real.sqrt (2 * (m : ℝ)) ≠ 0 := by positivity
  have hst_ne : Stirling.stirlingSeq m ≠ 0 := ne_of_gt hst_m
  field_simp [hme_ne, hsm_ne, hst_ne]

/-- Stirling-based two-sided asymptotic bound (`main.tex:549-560`): for `n = 3m` (`m ≥ 1`),
`|L_{m, m}| = Θ(3^n / n)` with explicit positive constants. -/
theorem trinomial_central_theta :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ m : ℕ, 1 ≤ m →
      c₁ * ((3 : ℝ) ^ (3 * m) / (3 * m : ℝ)) ≤ ((qmcGroup (constTrue (3 * m)) m m).card : ℝ) ∧
      ((qmcGroup (constTrue (3 * m)) m m).card : ℝ) ≤ c₂ * ((3 : ℝ) ^ (3 * m) / (3 * m : ℝ)) := by
  let U : ℝ := Real.exp 1 / Real.sqrt 2
  have hU_pos : 0 < U := by positivity
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hle_U (k : ℕ) (hk : 1 ≤ k) : Stirling.stirlingSeq k ≤ U := by
    cases k with
    | zero => omega
    | succ k' =>
      have h := Stirling.stirlingSeq'_antitone (Nat.zero_le k')
      simpa [U, Stirling.stirlingSeq_one] using h
  refine ⟨(Real.sqrt Real.pi / U ^ 3) * (3 * Real.sqrt 3 / 2),
    (U / (Real.sqrt Real.pi) ^ 3) * (3 * Real.sqrt 3 / 2),
    by positivity, by positivity, fun m hm ↦ ?_⟩
  rw [trinomial_stirling_eq hm]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ (3 * m) / (m : ℝ) := by positivity
  have hst_lo_m : Real.sqrt Real.pi ≤ Stirling.stirlingSeq m :=
    Stirling.sqrt_pi_le_stirlingSeq (by omega)
  have hst_hi_m : Stirling.stirlingSeq m ≤ U := hle_U m hm
  have hst_lo_3m : Real.sqrt Real.pi ≤ Stirling.stirlingSeq (3 * m) :=
    Stirling.sqrt_pi_le_stirlingSeq (by omega)
  have hst_hi_3m : Stirling.stirlingSeq (3 * m) ≤ U := hle_U (3 * m) (by omega)
  have hratio_lo : Real.sqrt Real.pi / U ^ 3 ≤
      Stirling.stirlingSeq (3 * m) / (Stirling.stirlingSeq m) ^ 3 := by
    have hst_m_pos : 0 < Stirling.stirlingSeq m := lt_of_lt_of_le hpi_pos hst_lo_m
    have hpow_le : (Stirling.stirlingSeq m) ^ 3 ≤ U ^ 3 :=
      pow_le_pow_left₀ hst_m_pos.le hst_hi_m 3
    exact div_le_div₀ (le_trans hpi_pos.le hst_lo_3m) hst_lo_3m (pow_pos hst_m_pos 3) hpow_le
  have hratio_hi : Stirling.stirlingSeq (3 * m) / (Stirling.stirlingSeq m) ^ 3 ≤
      U / (Real.sqrt Real.pi) ^ 3 := by
    have hpow_ge : (Real.sqrt Real.pi) ^ 3 ≤ (Stirling.stirlingSeq m) ^ 3 :=
      pow_le_pow_left₀ hpi_pos.le hst_lo_m 3
    exact div_le_div₀ hU_pos.le hst_hi_3m (by positivity) hpow_ge
  have h3eq : (3 : ℝ) ^ (3 * m) / (m : ℝ) = 3 * ((3 : ℝ) ^ (3 * m) / (3 * m : ℝ)) := by
    field_simp
  constructor
  · calc
      (Real.sqrt Real.pi / U ^ 3) * (3 * Real.sqrt 3 / 2) * ((3 : ℝ) ^ (3 * m) / (3 * m : ℝ))
        = (Real.sqrt Real.pi / U ^ 3) * (Real.sqrt 3 / 2) * ((3 : ℝ) ^ (3 * m) / (m : ℝ)) := by
          rw [h3eq]; ring
      _ ≤ (Stirling.stirlingSeq (3 * m) / (Stirling.stirlingSeq m) ^ 3) *
          (Real.sqrt 3 / 2) * ((3 : ℝ) ^ (3 * m) / (m : ℝ)) := by
          gcongr
  · calc
      (Stirling.stirlingSeq (3 * m) / (Stirling.stirlingSeq m) ^ 3) *
        (Real.sqrt 3 / 2) * ((3 : ℝ) ^ (3 * m) / (m : ℝ))
        ≤ (U / (Real.sqrt Real.pi) ^ 3) * (Real.sqrt 3 / 2) * ((3 : ℝ) ^ (3 * m) / (m : ℝ)) := by
          gcongr
      _ = (U / (Real.sqrt Real.pi) ^ 3) * (3 * Real.sqrt 3 / 2) *
          ((3 : ℝ) ^ (3 * m) / (3 * m : ℝ)) := by
          rw [h3eq]; ring

/-- Sharper form of Proposition 1 (`main.tex:536-564`): for `f = constTrue (3 * m)` (`m ≥ 1`),
`w = m + 1`, and `u = m - 1`, the Cartesian product `L_{w-1, u} × L_{w-1, u+1}` has size
`Ω(9^n / n^2)`. -/
theorem prop1_inefficient_heuristic_sharp :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m →
      let n := 3 * m
      let w := m + 1
      let u := m - 1
      c * ((9 : ℝ) ^ n / (n : ℝ) ^ 2) ≤
        ((qmcGroup (constTrue n) (w - 1) u ×ˢ
          qmcGroup (constTrue n) (w - 1) (u + 1)).card : ℝ) := by
  obtain ⟨c₁, _, hc₁_pos, _, htheta⟩ := trinomial_central_theta
  refine ⟨c₁ ^ 2 / 2, by positivity, fun m hm ↦ ?_⟩
  dsimp only
  have hw1 : m + 1 - 1 = m := by omega
  have hu1 : m - 1 + 1 = m := by omega
  rw [hw1, hu1, Finset.card_product, Nat.cast_mul]
  have hratio_real : ((m + 1 : ℕ) : ℝ) * ((qmcGroup (constTrue (3 * m)) m (m - 1)).card : ℝ) =
      (m : ℝ) * ((qmcGroup (constTrue (3 * m)) m m).card : ℝ) := by
    exact_mod_cast card_qmcGroup_constTrue_ratio hm
  have hhalf : (1 / 2 : ℝ) * ((qmcGroup (constTrue (3 * m)) m m).card : ℝ) ≤
      ((qmcGroup (constTrue (3 * m)) m (m - 1)).card : ℝ) := by
    have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hcard_nn : (0 : ℝ) ≤ ((qmcGroup (constTrue (3 * m)) m m).card : ℝ) :=
      Nat.cast_nonneg _
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    push_cast at hratio_real
    nlinarith
  have hlo := (htheta m hm).1
  have h9 : (9 : ℝ) ^ (3 * m) / (3 * (m : ℝ)) ^ 2 =
      ((3 : ℝ) ^ (3 * m) / (3 * (m : ℝ))) ^ 2 := by
    have h9eq : (9 : ℝ) = (3 : ℝ) ^ 2 := by norm_num
    rw [h9eq, ← pow_mul, mul_comm 2 (3 * m), pow_mul, div_pow]
  push_cast at h9 ⊢
  rw [h9]
  have hpos_rhs : 0 ≤ c₁ * ((3 : ℝ) ^ (3 * m) / (3 * m : ℝ)) := by positivity
  calc
    c₁ ^ 2 / 2 * ((3 : ℝ) ^ (3 * m) / (3 * m : ℝ)) ^ 2
      = (1 / 2 : ℝ) * (c₁ * ((3 : ℝ) ^ (3 * m) / (3 * m : ℝ))) *
          (c₁ * ((3 : ℝ) ^ (3 * m) / (3 * m : ℝ))) := by ring
    _ ≤ (1 / 2 : ℝ) * ((qmcGroup (constTrue (3 * m)) m m).card : ℝ) *
          ((qmcGroup (constTrue (3 * m)) m m).card : ℝ) := by
        have h1 : (1 / 2 : ℝ) * (c₁ * ((3 : ℝ) ^ (3 * m) / (3 * m : ℝ))) ≤
            (1 / 2 : ℝ) * ((qmcGroup (constTrue (3 * m)) m m).card : ℝ) := by linarith
        exact mul_le_mul h1 hlo hpos_rhs (by positivity)
    _ ≤ ((qmcGroup (constTrue (3 * m)) m (m - 1)).card : ℝ) *
          ((qmcGroup (constTrue (3 * m)) m m).card : ℝ) := by
        exact mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg _)

/-- **Proposition 1** (`main.tex:536-543`): there exists an infinite family of Boolean functions
`f_m` on `n = 3m` variables (namely `f_m = constTrue (3m)`) such that for `w = m + 1` and
`u = m - 1`, `|L_{w-1, u} × L_{w-1, u+1}| = Ω(6^n / n^3)`. -/
theorem prop1_inefficient_heuristic :
    ∃ (f : ∀ m : ℕ, Cslib.BooleanFunction (3 * m)) (c : ℝ), 0 < c ∧
      ∀ m : ℕ, 1 ≤ m →
        ∃ w u : ℕ, 1 ≤ w ∧ w ≤ 3 * m ∧ u + 1 ≤ 3 * m - (w - 1) ∧
          c * ((6 : ℝ) ^ (3 * m) / ((3 * m : ℕ) : ℝ) ^ 3) ≤
            ((qmcGroup (f m) (w - 1) u ×ˢ qmcGroup (f m) (w - 1) (u + 1)).card : ℝ) := by
  obtain ⟨c, hc_pos, hsharp⟩ := prop1_inefficient_heuristic_sharp
  refine ⟨fun m ↦ constTrue (3 * m), c, hc_pos, fun m hm ↦ ⟨m + 1, m - 1, by omega, by omega,
    by omega, ?_⟩⟩
  have h1 := hsharp m hm
  dsimp only at h1
  have h69 : (6 : ℝ) ^ (3 * m) / ((3 * m : ℕ) : ℝ) ^ 3 ≤
      (9 : ℝ) ^ (3 * m) / ((3 * m : ℕ) : ℝ) ^ 2 := by
    have hn_ge : (1 : ℝ) ≤ ((3 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 3 * m)
    have hpow : (6 : ℝ) ^ (3 * m) ≤ (9 : ℝ) ^ (3 * m) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) (3 * m)
    have hden : ((3 * m : ℕ) : ℝ) ^ 2 ≤ ((3 * m : ℕ) : ℝ) ^ 3 := by nlinarith
    exact div_le_div₀ (by positivity) hpow (by positivity) hden
  exact le_trans (mul_le_mul_of_nonneg_left h69 hc_pos.le) h1

/-! ### Wegener's neighbor bound (`main.tex:572`) and Section 5 SparseQMC properties -/

/-- Wegener's neighbor bound (`main.tex:572`): for any string `t ∈ Σ^n`, the number of strings
`s ∈ Σ^n` compatible with `t` (obtained by replacing one `1` with `0`) equals `t.onesCount ≤ n`. -/
theorem card_compatible_left_le {n : ℕ} (t : Minterm n) :
    (Finset.univ.filter fun s : Minterm n ↦ Minterm.Compatible s t).card ≤ n := by
  cases n with
  | zero =>
    have hempty : (Finset.univ.filter fun s : Minterm 0 ↦ Minterm.Compatible s t) = ∅ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨i, _⟩
      exact Fin.elim0 i
    rw [hempty]
    exact Nat.le_refl 0
  | succ k =>
    have hle : (Finset.univ.filter fun s : Minterm (k + 1) ↦ Minterm.Compatible s t).card ≤
        t.onesCount := by
      rw [Minterm.onesCount_eq_card_filter_one]
      refine Finset.card_le_card_of_injOn
        (fun s ↦ if h : ∃ i : Fin (k + 1), Minterm.CompatibleAt i s t then Classical.choose h
          else 0) ?_ ?_
      · intro s hs
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        have hex : ∃ i : Fin (k + 1), Minterm.CompatibleAt i s t := hs
        simp only [hex, ↓reduceDIte]
        exact (Classical.choose_spec hex).2.1
      · intro s₁ hs₁ s₂ hs₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
        have hex₁ : ∃ i : Fin (k + 1), Minterm.CompatibleAt i s₁ t := hs₁
        have hex₂ : ∃ i : Fin (k + 1), Minterm.CompatibleAt i s₂ t := hs₂
        simp only [hex₁, hex₂, ↓reduceDIte] at heq
        have hspec₁ := Classical.choose_spec hex₁
        have hspec₂ := Classical.choose_spec hex₂
        rw [← heq] at hspec₂
        funext j
        by_cases hj : j = Classical.choose hex₁
        · subst hj; rw [hspec₁.1, hspec₂.1]
        · rw [hspec₁.2.2 j hj, hspec₂.2.2 j hj]
    have hsum := Minterm.zerosCount_add_onesCount_add_weight t
    omega

/-- 2-bit encoding of a ternary symbol (`main.tex:915-918`): `0 ↦ 00₂ = 0`, `1 ↦ 01₂ = 1`,
`* ↦ 10₂ = 2`. -/
@[expose]
def encode2BitVal {n : ℕ} (s : Minterm n) : ℕ :=
  ∑ i : Fin n, 4 ^ i.val * (s i).toNat

theorem encode2BitVal_lt {n : ℕ} (s : Minterm n) : encode2BitVal s < 4 ^ n := by
  induction n with
  | zero => simp [encode2BitVal]
  | succ n ih =>
    unfold encode2BitVal
    rw [Fin.sum_univ_castSucc]
    have hprev : ∑ i : Fin n, 4 ^ i.val * (s i.castSucc).toNat < 4 ^ n :=
      ih (fun i ↦ s i.castSucc)
    have hlast : (s (Fin.last n)).toNat ≤ 2 := Nat.le_of_lt_succ (Symbol.toNat_lt_three _)
    have h1 : 4 ^ n * (s (Fin.last n)).toNat ≤ 4 ^ n * 2 := Nat.mul_le_mul_left (4 ^ n) hlast
    have hpow : 4 ^ (n + 1) = 4 ^ n * 4 := by ring
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

theorem encode2BitVal_div_mod {n : ℕ} (s : Minterm n) (i : Fin n) :
    (encode2BitVal s / 4 ^ i.val) % 4 = (s i).toNat := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    unfold encode2BitVal
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hprev_lt : ∑ j : Fin n, 4 ^ j.val * (s j.castSucc).toNat < 4 ^ n :=
      encode2BitVal_lt (fun j ↦ s j.castSucc)
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.val_last]
      rw [Nat.add_mul_div_left _ _ (by positivity : 0 < 4 ^ n),
        Nat.div_eq_of_lt hprev_lt, zero_add]
      exact Nat.mod_eq_of_lt (lt_trans (Symbol.toNat_lt_three _) (by decide))
    · simp only [Fin.val_castSucc]
      have hpow : 4 ^ n = 4 ^ j.val * 4 ^ (n - j.val) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt j.isLt)]
      have hpow4 : 4 ∣ 4 ^ (n - j.val) :=
        dvd_pow_self 4 (Nat.sub_ne_zero_of_lt j.isLt)
      rw [hpow, mul_assoc,
        Nat.add_mul_div_left _ _ (by positivity : 0 < 4 ^ j.val)]
      obtain ⟨q, hq⟩ := hpow4
      rw [hq, mul_assoc, Nat.add_mul_mod_self_left]
      exact ih (fun k ↦ s k.castSucc) j

/-- The 2-bit-per-symbol injective embedding `Σ^n ↪ Fin (4^n)` used in SparseQMC
(`main.tex:915-918`). -/
@[expose]
def encode2Bit (n : ℕ) : Minterm n ↪ Fin (4 ^ n) where
  toFun s := ⟨encode2BitVal s, encode2BitVal_lt s⟩
  inj' s t h := by
    funext i
    have hv : encode2BitVal s = encode2BitVal t := congrArg Fin.val h
    have hi : (s i).toNat = (t i).toNat := by
      rw [← encode2BitVal_div_mod s i, ← encode2BitVal_div_mod t i, hv]
    exact Symbol.equivFin3.injective (Fin.ext hi)

/-- **Avoiding repeated implicant generation in SparseQMC** (`main.tex:923`): every implicant `u`
with at least one wildcard has a unique triple `(i, s, t)` of compatible implicants `s, t` merging
to `u` at coordinate `i` such that no coordinate `< i` is a wildcard in `s`. -/
theorem existsUnique_firstWildcard_merge {n : ℕ} {f : Cslib.BooleanFunction n}
    {u : Minterm n} (hu : IsImplicant f u) (hw : 0 < u.weight) :
    ∃! p : Fin n × Minterm n × Minterm n,
      Minterm.CompatibleAt p.1 p.2.1 p.2.2 ∧
      Minterm.combineAt p.1 p.2.1 = u ∧
      IsImplicant f p.2.1 ∧ IsImplicant f p.2.2 ∧
      (∀ j : Fin n, j < p.1 → p.2.1 j ≠ .star) := by
  have hne : (Finset.univ.filter fun i : Fin n ↦ u i = .star).Nonempty := Finset.card_pos.mp hw
  let i₀ : Fin n := (Finset.univ.filter fun i : Fin n ↦ u i = .star).min' hne
  have hi₀_mem : u i₀ = .star := by
    have h := Finset.min'_mem (Finset.univ.filter fun i : Fin n ↦ u i = .star) hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h
  have hi₀_min : ∀ j : Fin n, j < i₀ → u j ≠ .star := by
    intro j hj hstar
    have hmem : j ∈ Finset.univ.filter fun i : Fin n ↦ u i = .star := by simp [hstar]
    have hle := Finset.min'_le _ _ hmem
    exact not_lt.mpr hle hj
  have hsplit := (isImplicant_iff_update_zero_and_one f u hi₀_mem).mp hu
  refine ⟨(i₀, Function.update u i₀ .zero, Function.update u i₀ .one), ?_, ?_⟩
  · refine ⟨⟨by simp, by simp, fun j hj ↦ by simp [Function.update_of_ne hj]⟩, ?_,
      hsplit.1, hsplit.2, ?_⟩
    · funext j
      by_cases hji : j = i₀
      · subst hji; simp [hi₀_mem]
      · rw [Minterm.combineAt_of_ne hji]; exact Function.update_of_ne hji ..
    · intro j hj
      dsimp only at hj ⊢
      rw [Function.update_of_ne (ne_of_lt hj)]
      exact hi₀_min j hj
  · rintro ⟨i, s, t⟩ ⟨hcomp, hcomb, _, _, hno⟩
    dsimp only at hcomp hcomb hno
    have hui : u i = .star := by rw [← hcomb]; exact Minterm.combineAt_self i s
    have hi_ge : i₀ ≤ i :=
      Finset.min'_le _ _ (by simp [hui])
    have hi_le : i ≤ i₀ := by
      by_contra hgt
      push Not at hgt
      have hsi₀ : s i₀ ≠ .star := hno i₀ hgt
      have hEq : u i₀ = s i₀ := by
        rw [← hcomb, Minterm.combineAt_of_ne (ne_of_lt hgt)]
      exact hsi₀ (hEq.symm.trans hi₀_mem)
    have hi_eq : i = i₀ := le_antisymm hi_le hi_ge
    subst hi_eq
    have hs_eq : s = Function.update u i₀ .zero := by
      rw [← hcomb]; exact hcomp.update_zero_combineAt.symm
    have ht_eq : t = Function.update u i₀ .one := by
      rw [← hcomb]; exact hcomp.update_one_combineAt.symm
    exact Prod.ext rfl (Prod.ext hs_eq ht_eq)

end Papers.arxiv_2302_10083
