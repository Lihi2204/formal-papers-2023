module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Krachun, Rozalina Mirgalimova,
   "Strong greedoid structure of $r$-removed $P$-orderings", arXiv:2309.10104,
   https://arxiv.org/abs/2309.10104. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Papers.arxiv_2309_10104.RemovedPerimeter

/-!
# $r$-Removed $P$-Orderings on Dedekind Domains

This module specializes the unconditional ultra-triple $r$-removed perimeter and strong-greedoid
theory of `Papers.arxiv_2309_10104.RemovedPerimeter` to Dedekind domains `(S, w ≡ 0, d_{P,h})`
with $d_{P,h}(a, b) := -\max(h, \nu_P(a - b))$ for a nonzero prime ideal $P \subset D$ and
$h \in \mathbb{Z}_{\ge 0}$, anchored to `main.tex` (Remark 3, deriving Bhargava's theorems for
$r$-removed $P$-orderings). All declarations reside in
`namespace Papers.arxiv_2309_10104.UltraTriple`.

## Main declarations

- **Valuations and ultrametric distance on Dedekind domains**: `dedekindVal`,
  `dedekindVal_def`, `dedekindVal_neg`, `dedekindVal_zero`,
  `intValuation_eq_exp_neg_dedekindVal`, `min_dedekindVal_le_add`,
  `dedekindDist`, `dedekindDist_def`, `dedekindDist_zero`,
  `dedekindDist_eq_min`, `dedekindDist_symm`,
  `dedekindDist_nonpos`, `isUltraTriple_dedekindDist`.
- **Remark 3 specializations**: `dedekind_removed_greedy_increment_invariant`,
  `dedekind_greedy_hasMaxRemovedPerim`,
  `dedekind_exists_isGreedyRemovedPerm_prefix`,
  `dedekind_isStrongGreedoid_removedMaxPerim`,
  `dedekind_removed_greedy_increment_invariant_of_isPrime`.
- **Concrete witness on `(ℤ, Ideal.span {(3 : ℤ)})`**: `v3Int`,
  `dedekindVal_v3Int_eq_padicValInt`, `dedekindDist_v3Int_eq`,
  `S3`, `S3_def`, `isGreedyRemovedPerm_S3_09327`,
  `isGreedyRemovedPerm_S3_39270`, `witness_dedekind_int3_increment`,
  `hasMaxRemovedPerim_S3_093`, `not_hasMaxRemovedPerim_S3_0927`,
  `witness_dedekind_int3_joint`.

## Source correspondence

Anchored to `main.tex`:

- Remark 3: `dedekindVal`, `dedekindDist`, `isUltraTriple_dedekindDist`,
  `dedekind_removed_greedy_increment_invariant`, and
  `dedekind_removed_greedy_increment_invariant_of_isPrime`.
- Corollary 1.1, Theorem 1, Theorem 2, and Theorem 3 specialized to `(S, w ≡ 0, d_{P,h})`:
  `dedekind_removed_greedy_increment_invariant`,
  `dedekind_greedy_hasMaxRemovedPerim`,
  `dedekind_exists_isGreedyRemovedPerm_prefix`, and
  `dedekind_isStrongGreedoid_removedMaxPerim`.
-/

@[expose] public section

namespace Papers.arxiv_2309_10104.UltraTriple

/-! ### 1. Valuations and `d_{P,h}` Distance on Dedekind Domains -/

section DedekindVal

section RingVal

variable {D : Type*} [CommRing D]

/-- The `v`-adic valuation on a Dedekind domain `D` at a height-one prime `v`, defined as the
multiplicity of `v.asIdeal` in the principal ideal `Ideal.span {a}`. Defaults to `0` at `a = 0`.
-/
noncomputable def dedekindVal (v : IsDedekindDomain.HeightOneSpectrum D) (a : D) : ℕ :=
  multiplicity v.asIdeal (Ideal.span {a})

/-- Definitional unfolding of `UltraTriple.dedekindVal`. -/
theorem dedekindVal_def (v : IsDedekindDomain.HeightOneSpectrum D) (a : D) :
    dedekindVal v a = multiplicity v.asIdeal (Ideal.span {a}) :=
  rfl

/-- Negation invariance of `UltraTriple.dedekindVal`. -/
@[simp]
lemma dedekindVal_neg (v : IsDedekindDomain.HeightOneSpectrum D) (a : D) :
    dedekindVal v (-a) = dedekindVal v a := by
  rw [dedekindVal_def, dedekindVal_def, Ideal.span_singleton_neg]

/-- At `0`, `UltraTriple.dedekindVal` evaluates to the guarded default `0`. -/
@[simp]
lemma dedekindVal_zero (v : IsDedekindDomain.HeightOneSpectrum D) :
    dedekindVal v 0 = 0 := by
  rw [dedekindVal_def, Ideal.span_singleton_zero]
  exact multiplicity_eq_zero_of_not_finiteMultiplicity fun h ↦ h.ne_zero rfl

/-- The truncated `v`-adic distance `d_{P,h}(a, b) := -(max h (dedekindVal v (a - b)) : ℝ)`
for a height-one prime `v` on a Dedekind domain `D` and parameter `h : ℕ`. -/
noncomputable def dedekindDist (v : IsDedekindDomain.HeightOneSpectrum D) (h : ℕ)
    (a b : D) : ℝ :=
  -(max h (dedekindVal v (a - b)) : ℝ)

/-- Definitional unfolding of `UltraTriple.dedekindDist`. -/
theorem dedekindDist_def (v : IsDedekindDomain.HeightOneSpectrum D) (h : ℕ) (a b : D) :
    dedekindDist v h a b = -(max h (dedekindVal v (a - b)) : ℝ) :=
  rfl

/-- At `h = 0`, `dedekindDist v 0 a b` reduces to `-(dedekindVal v (a - b) : ℝ)`. -/
@[simp]
lemma dedekindDist_zero (v : IsDedekindDomain.HeightOneSpectrum D) (a b : D) :
    dedekindDist v 0 a b = -(dedekindVal v (a - b) : ℝ) := by
  simp [dedekindDist_def]

/-- Truncation identity expressing `dedekindDist v h` as `min (-(h : ℝ))` applied to
`dedekindDist v 0`. -/
lemma dedekindDist_eq_min (v : IsDedekindDomain.HeightOneSpectrum D) (h : ℕ) (a b : D) :
    dedekindDist v h a b = min (-(h : ℝ)) (dedekindDist v 0 a b) := by
  rw [dedekindDist_def, dedekindDist_zero, min_neg_neg]

/-- Symmetry of `dedekindDist v h`. -/
lemma dedekindDist_symm (v : IsDedekindDomain.HeightOneSpectrum D) (h : ℕ) (a b : D) :
    dedekindDist v h a b = dedekindDist v h b a := by
  rw [dedekindDist_def, dedekindDist_def, ← neg_sub b a, dedekindVal_neg]

/-- `dedekindDist v h` is always nonpositive. -/
lemma dedekindDist_nonpos (v : IsDedekindDomain.HeightOneSpectrum D) (h : ℕ) (a b : D) :
    dedekindDist v h a b ≤ 0 := by
  rw [dedekindDist_def]
  exact neg_nonpos.mpr (le_max_of_le_left (Nat.cast_nonneg _))

end RingVal

variable {D : Type*} [CommRing D] [IsDedekindDomain D]

/-- For nonzero `a : D`, `v.intValuation a` equals `WithZero.exp (-(dedekindVal v a : ℤ))`. -/
theorem intValuation_eq_exp_neg_dedekindVal (v : IsDedekindDomain.HeightOneSpectrum D)
    {a : D} (ha : a ≠ 0) :
    v.intValuation a = WithZero.exp (-(dedekindVal v a : ℤ)) := by
  rw [dedekindVal_def]
  exact v.intValuation_eq_exp_neg_multiplicity ha

/-- Ultrametric inequality for `dedekindVal`: whenever `a + b ≠ 0`,
`min (dedekindVal v a) (dedekindVal v b) ≤ dedekindVal v (a + b)`. -/
theorem min_dedekindVal_le_add (v : IsDedekindDomain.HeightOneSpectrum D)
    {a b : D} (hab : a + b ≠ 0) :
    min (dedekindVal v a) (dedekindVal v b) ≤ dedekindVal v (a + b) := by
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb]
    · have hval := v.intValuation.map_add_le_max' a b
      change v.intValuation (a + b) ≤ max (v.intValuation a) (v.intValuation b) at hval
      rw [intValuation_eq_exp_neg_dedekindVal v hab,
        intValuation_eq_exp_neg_dedekindVal v ha,
        intValuation_eq_exp_neg_dedekindVal v hb,
        le_max_iff, WithZero.exp_eq_coe_ofAdd, WithZero.exp_eq_coe_ofAdd,
        WithZero.exp_eq_coe_ofAdd, WithZero.coe_le_coe, WithZero.coe_le_coe,
        ← le_max_iff] at hval
      exact IsDedekindDomain.HeightOneSpectrum.intValuation.le_max_iff_min_le.mp hval

private lemma isUltraTriple_dedekindDist_zero (v : IsDedekindDomain.HeightOneSpectrum D) :
    IsUltraTriple D (dedekindDist v 0) where
  symm _ _ _ := dedekindDist_symm v 0 _ _
  ultrametric a b c hab hbc hac := by
    simp only [dedekindDist_zero]
    have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
    have hadd : (a - c) + (c - b) = a - b := sub_add_sub_cancel a c b
    have hmin := min_dedekindVal_le_add v (a := a - c) (b := c - b) (hadd ▸ hab')
    rw [hadd, ← neg_sub b c, dedekindVal_neg] at hmin
    have hle : min (dedekindVal v (a - c) : ℝ) (dedekindVal v (b - c) : ℝ) ≤
        (dedekindVal v (a - b) : ℝ) := by
      rw [← Nat.cast_min]
      exact Nat.cast_le.mpr hmin
    calc
      -(dedekindVal v (a - b) : ℝ)
        ≤ -min (dedekindVal v (a - c) : ℝ) (dedekindVal v (b - c) : ℝ) := neg_le_neg hle
      _ = max (-(dedekindVal v (a - c) : ℝ)) (-(dedekindVal v (b - c) : ℝ)) :=
        (max_neg_neg _ _).symm

/-- For any height-one prime `v` on a Dedekind domain `D` and parameter `h : ℕ`,
`dedekindDist v h` is an ultra triple distance on `D`. -/
theorem isUltraTriple_dedekindDist (v : IsDedekindDomain.HeightOneSpectrum D) (h : ℕ) :
    IsUltraTriple D (dedekindDist v h) := by
  have hUT0 : IsUltraTriple D (dedekindDist v 0) := isUltraTriple_dedekindDist_zero v
  have hmono : Monotone (fun t : ℝ ↦ min (-(h : ℝ)) t) := fun _ _ hxy ↦ min_le_min_left _ hxy
  have hcomp : IsUltraTriple D (fun a b ↦ min (-(h : ℝ)) (dedekindDist v 0 a b)) :=
    IsUltraTriple.comp_monotone (d := dedekindDist v 0) hmono
  refine (isUltraTriple_iff (dedekindDist v h)).mpr ⟨?_, ?_⟩
  · intro a b hab
    rw [dedekindDist_eq_min v h a b, dedekindDist_eq_min v h b a]
    exact hcomp.symm hab
  · intro a b c hab hbc hac
    simp_rw [dedekindDist_eq_min v h]
    exact hcomp.ultrametric hab hbc hac

end DedekindVal

/-! ### 2. Specializations to Dedekind Domains -/

section DedekindSpec

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [DecidableEq D]

/-- Specialization of greedy-increment invariance to `(S, w ≡ 0, dedekindDist v h)`: the sequence
of $r$-removed distance increments `removedDist (dedekindDist v h) r (c.take j).toFinset c[j]`
does not depend on the choice of greedy $r$-removed permutation `c` of `S`. -/
theorem dedekind_removed_greedy_increment_invariant
    {v : IsDedekindDomain.HeightOneSpectrum D} {h r : ℕ} {S : Finset D} {c₁ c₂ : List D}
    (hc₁ : IsGreedyRemovedPerm (fun _ : D ↦ (0 : ℝ)) (dedekindDist v h) r S c₁)
    (hc₂ : IsGreedyRemovedPerm (fun _ : D ↦ (0 : ℝ)) (dedekindDist v h) r S c₂)
    {j : ℕ} (hj₁ : j < c₁.length) (hj₂ : j < c₂.length) :
    removedDist (dedekindDist v h) r (c₁.take j).toFinset c₁[j] =
      removedDist (dedekindDist v h) r (c₂.take j).toFinset c₂[j] := by
  have hUT : IsUltraTriple D (dedekindDist v h) := isUltraTriple_dedekindDist v h
  simpa using removed_greedy_increment_invariant hc₁ hc₂ hj₁ hj₂

/-- Every `k`-prefix `(c.take k).toFinset` of a greedy $r$-removed permutation `c` of `S` under
`(w ≡ 0, dedekindDist v h)` maximizes `removedSetPerim` among all `k`-subsets of `S`. -/
theorem dedekind_greedy_hasMaxRemovedPerim
    {v : IsDedekindDomain.HeightOneSpectrum D} {h r : ℕ} {S : Finset D} {c : List D}
    (hc : IsGreedyRemovedPerm (fun _ : D ↦ (0 : ℝ)) (dedekindDist v h) r S c)
    {k : ℕ} (hk : k ≤ c.length) :
    HasMaxRemovedPerim (fun _ : D ↦ (0 : ℝ)) (dedekindDist v h) r S (c.take k).toFinset := by
  have hUT : IsUltraTriple D (dedekindDist v h) := isUltraTriple_dedekindDist v h
  exact hc.hasMaxRemovedPerim_take hk

/-- Any `k`-subset `A ⊆ S` with maximum $r$-removed perimeter under `(w ≡ 0, dedekindDist v h)`
is the `k`-prefix of a greedy $r$-removed permutation of `S` of length `m` whenever
`k ≤ m ≤ S.card`. -/
theorem dedekind_exists_isGreedyRemovedPerm_prefix
    {v : IsDedekindDomain.HeightOneSpectrum D} {h r : ℕ} {S A : Finset D} {m k : ℕ}
    (hm : m ≤ S.card) (hk : k ≤ m)
    (hA : HasMaxRemovedPerim (fun _ : D ↦ (0 : ℝ)) (dedekindDist v h) r S A)
    (hAcard : A.card = k) :
    ∃ c, IsGreedyRemovedPerm (fun _ : D ↦ (0 : ℝ)) (dedekindDist v h) r S c ∧
      c.length = m ∧ (c.take k).toFinset = A := by
  have hUT : IsUltraTriple D (dedekindDist v h) := isUltraTriple_dedekindDist v h
  exact exists_isGreedyRemovedPerm_prefix_of_hasMaxRemovedPerim hm hk hA hAcard

/-- The subsets of `S` maximizing $r$-removed perimeter under `(w ≡ 0, dedekindDist v h)` form a
strong greedoid on `S`. -/
theorem dedekind_isStrongGreedoid_removedMaxPerim
    (v : IsDedekindDomain.HeightOneSpectrum D) (h r : ℕ) (S : Finset D) :
    PaperLib.Greedoid.IsStrongGreedoid S
      {A : Finset D | HasMaxRemovedPerim (fun _ : D ↦ (0 : ℝ)) (dedekindDist v h) r S A} := by
  have hUT : IsUltraTriple D (dedekindDist v h) := isUltraTriple_dedekindDist v h
  exact isStrongGreedoid_removedMaxPerim (fun _ : D ↦ (0 : ℝ)) (dedekindDist v h) r S

/-- Prime-ideal form of greedy-increment invariance: for any nonzero prime ideal `P` of `D`,
every greedy $r$-removed permutation of `S` with respect to `(w ≡ 0, dedekindDist v h)` (where `v`
is the height-one spectrum element associated to `P`) yields the same sequence of $r$-removed
distance increments. -/
theorem dedekind_removed_greedy_increment_invariant_of_isPrime
    {P : Ideal D} [P.IsPrime] (hP : P ≠ ⊥) {h r : ℕ} {S : Finset D} {c₁ c₂ : List D}
    (hc₁ : IsGreedyRemovedPerm (fun _ : D ↦ (0 : ℝ))
      (dedekindDist (IsDedekindDomain.HeightOneSpectrum.ofPrime
        (Ideal.prime_of_isPrime hP inferInstance)) h) r S c₁)
    (hc₂ : IsGreedyRemovedPerm (fun _ : D ↦ (0 : ℝ))
      (dedekindDist (IsDedekindDomain.HeightOneSpectrum.ofPrime
        (Ideal.prime_of_isPrime hP inferInstance)) h) r S c₂)
    {j : ℕ} (hj₁ : j < c₁.length) (hj₂ : j < c₂.length) :
    removedDist (dedekindDist (IsDedekindDomain.HeightOneSpectrum.ofPrime
      (Ideal.prime_of_isPrime hP inferInstance)) h) r (c₁.take j).toFinset c₁[j] =
      removedDist (dedekindDist (IsDedekindDomain.HeightOneSpectrum.ofPrime
        (Ideal.prime_of_isPrime hP inferInstance)) h) r (c₂.take j).toFinset c₂[j] :=
  dedekind_removed_greedy_increment_invariant hc₁ hc₂ hj₁ hj₂

end DedekindSpec

/-! ### 3. Concrete Intended-Domain Witness on `(ℤ, Ideal.span {(3 : ℤ)})` -/

section Int3Witness

/-- The height-one prime spectrum element of `ℤ` corresponding to the nonzero prime ideal
`Ideal.span {(3 : ℤ)}`. -/
def v3Int : IsDedekindDomain.HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(3 : ℤ)}
  isPrime := (Ideal.span_singleton_prime (by decide : (3 : ℤ) ≠ 0)).mpr
    (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3))
  ne_bot := mt Ideal.span_singleton_eq_bot.mp (by decide)

/-- On nonzero integers, `dedekindVal v3Int a` equals the `3`-adic valuation `padicValInt 3 a`.
-/
theorem dedekindVal_v3Int_eq_padicValInt {a : ℤ} (ha : a ≠ 0) :
    dedekindVal v3Int a = padicValInt 3 a := by
  have hne : Ideal.span {a} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha
  have hfinI : FiniteMultiplicity v3Int.asIdeal (Ideal.span {a}) :=
    FiniteMultiplicity.of_prime_left v3Int.prime hne
  have hfin3 : FiniteMultiplicity (3 : ℤ) a := Int.finiteMultiplicity_iff.mpr ⟨by decide, ha⟩
  rw [dedekindVal_def, ← ENat.natCast_inj, ← hfinI.emultiplicity_eq_multiplicity,
    show v3Int.asIdeal = Ideal.span {(3 : ℤ)} from rfl, Ideal.emultiplicity_span_eq_emultiplicity,
    hfin3.emultiplicity_eq_multiplicity, ENat.natCast_inj]
  exact (padicValInt.of_ne_one_ne_zero (p := 3) (z := a)).symm

/-- On distinct integers `a ≠ b`, `dedekindDist v3Int h a b` equals
`-(max h (padicValInt 3 (a - b)) : ℝ)`. -/
theorem dedekindDist_v3Int_eq (h : ℕ) {a b : ℤ} (hab : a ≠ b) :
    dedekindDist v3Int h a b = -(max h (padicValInt 3 (a - b)) : ℝ) := by
  rw [dedekindDist_def, dedekindVal_v3Int_eq_padicValInt (sub_ne_zero.mpr hab)]

/-- Concrete four-element subset `{0, 3, 9, 27}` of `ℤ`. -/
def S3 : Finset ℤ := {0, 3, 9, 27}

/-- Definitional unfolding of `UltraTriple.S3`. -/
theorem S3_def : S3 = ({0, 3, 9, 27} : Finset ℤ) := rfl

private lemma removedDist_one_pair {E : Type*} [DecidableEq E] (d : E → E → ℝ)
    {a b : E} (hab : a ≠ b) (x : E) :
    removedDist d 1 {a, b} x = max (d a x) (d b x) := by
  have hcard : ({a, b} : Finset E).card = 2 := Finset.card_pair hab
  refine le_antisymm ?_ (max_le
    (by simpa using le_removedDist_of_subset_card d
          (Finset.singleton_subset_iff.mpr (by simp)) (by simp [hcard]) x)
    (by simpa using le_removedDist_of_subset_card d
          (Finset.singleton_subset_iff.mpr (by simp)) (by simp [hcard]) x))
  obtain ⟨T, hT, hsum⟩ := exists_powersetCard_removedDist_eq d 1 {a, b} x
  obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
  obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp (hcard ▸ hTcard)
  rw [← hsum, Finset.sum_singleton]
  rcases (by simpa using hTsub (Finset.mem_singleton_self z) : z = a ∨ z = b) with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

private lemma dedekindDist_v3Int_one_eval {a b : ℤ} (hab : a ≠ b) (k : ℕ)
    (hk : (3 : ℕ) ^ k ∣ (a - b).natAbs) (hsucc : ¬ (3 : ℕ) ^ (k + 1) ∣ (a - b).natAbs) :
    dedekindDist v3Int 1 a b = -(max 1 k : ℝ) := by
  rw [dedekindDist_v3Int_eq 1 hab]
  have hval : padicValInt 3 (a - b) = k := multiplicity_eq_of_dvd_of_not_dvd hk hsucc
  rw [hval, Nat.cast_one]

private lemma isGreedyRemovedPerm_S3_step (a b c d : ℤ)
    (hnodup : [a, b, c, d].Nodup) (hset : [a, b, c, d].toFinset = S3)
    (hstep2 : removedDist (dedekindDist v3Int 1) 1 {a, b} d ≤
      removedDist (dedekindDist v3Int 1) 1 {a, b} c) :
    IsGreedyRemovedPerm (fun _ : ℤ ↦ (0 : ℝ)) (dedekindDist v3Int 1) 1 S3 [a, b, c, d] := by
  rw [isGreedyRemovedPerm_iff]
  refine ⟨hnodup, hset ▸ Finset.Subset.rfl, fun i hi x hx ↦ ?_⟩
  rcases (by simp only [List.length_cons, List.length_nil] at hi; omega :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · simp only [List.take_zero, List.nil_append, List.take_succ_cons]
    rw [show ([x] : List ℤ) = [] ++ [x] from rfl, show ([a] : List ℤ) = [] ++ [a] from rfl,
      removedOrderedPerim_append_singleton, removedOrderedPerim_append_singleton,
      List.toFinset_nil, removedDist_empty, removedDist_empty, removedOrderedPerim_nil]
  · simp only [List.take_succ_cons, List.take_zero]
    rw [show ([a, b] : List ℤ) = [a] ++ [b] from rfl, removedOrderedPerim_append_singleton,
      removedOrderedPerim_append_singleton, removedDist_of_card_le _ (by simp),
      removedDist_of_card_le _ (by simp)]
  · simp only [List.take_succ_cons, List.take_zero] at hx ⊢
    have hx_mem : x ∈ ([a, b, c, d] : List ℤ).toFinset \ ([a, b] : List ℤ).toFinset := by
      simpa [hset] using hx
    have hcd : x = c ∨ x = d := by
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_sdiff,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hx_mem
      tauto
    have hfin : ([a, b] : List ℤ).toFinset = {a, b} := by simp
    rw [show ([a, b, c] : List ℤ) = [a, b] ++ [c] from rfl,
      removedOrderedPerim_append_singleton, removedOrderedPerim_append_singleton, hfin]
    rcases hcd with rfl | rfl
    · exact le_rfl
    · simpa [add_assoc] using hstep2
  · simp only [List.take_succ_cons, List.take_zero] at hx ⊢
    have hx_mem : x ∈ ([a, b, c, d] : List ℤ).toFinset \ ([a, b, c] : List ℤ).toFinset := by
      simpa [hset] using hx
    have hxd : x = d := by
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_sdiff,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hx_mem
      tauto
    subst hxd
    exact le_rfl

private lemma removedDist_v3Int_09_3 :
    removedDist (dedekindDist v3Int 1) 1 ({0, 9} : Finset ℤ) 3 = -1 := by
  rw [removedDist_one_pair _ (by decide : (0 : ℤ) ≠ 9),
    dedekindDist_v3Int_one_eval (by decide : (0 : ℤ) ≠ 3) 1 (by decide) (by decide),
    dedekindDist_v3Int_one_eval (by decide : (9 : ℤ) ≠ 3) 1 (by decide) (by decide)]
  norm_num

private lemma removedDist_v3Int_09_27 :
    removedDist (dedekindDist v3Int 1) 1 ({0, 9} : Finset ℤ) 27 = -2 := by
  rw [removedDist_one_pair _ (by decide : (0 : ℤ) ≠ 9),
    dedekindDist_v3Int_one_eval (by decide : (0 : ℤ) ≠ 27) 3 (by decide) (by decide),
    dedekindDist_v3Int_one_eval (by decide : (9 : ℤ) ≠ 27) 2 (by decide) (by decide)]
  norm_num

private lemma removedDist_v3Int_39_27 :
    removedDist (dedekindDist v3Int 1) 1 ({3, 9} : Finset ℤ) 27 = -1 := by
  rw [removedDist_one_pair _ (by decide : (3 : ℤ) ≠ 9),
    dedekindDist_v3Int_one_eval (by decide : (3 : ℤ) ≠ 27) 1 (by decide) (by decide),
    dedekindDist_v3Int_one_eval (by decide : (9 : ℤ) ≠ 27) 2 (by decide) (by decide)]
  norm_num

private lemma removedDist_v3Int_39_0 :
    removedDist (dedekindDist v3Int 1) 1 ({3, 9} : Finset ℤ) 0 = -1 := by
  rw [removedDist_one_pair _ (by decide : (3 : ℤ) ≠ 9),
    dedekindDist_v3Int_one_eval (by decide : (3 : ℤ) ≠ 0) 1 (by decide) (by decide),
    dedekindDist_v3Int_one_eval (by decide : (9 : ℤ) ≠ 0) 2 (by decide) (by decide)]
  norm_num

/-- `[0, 9, 3, 27]` is a greedy `1`-removed permutation of `S3 = {0, 3, 9, 27}` for
`(w ≡ 0, dedekindDist v3Int 1)`. -/
theorem isGreedyRemovedPerm_S3_09327 :
    IsGreedyRemovedPerm (fun _ : ℤ ↦ (0 : ℝ)) (dedekindDist v3Int 1) 1 S3 [0, 9, 3, 27] := by
  refine isGreedyRemovedPerm_S3_step 0 9 3 27 (by decide) (by decide) ?_
  rw [removedDist_v3Int_09_27, removedDist_v3Int_09_3]
  norm_num

/-- `[3, 9, 27, 0]` is a greedy `1`-removed permutation of `S3 = {0, 3, 9, 27}` for
`(w ≡ 0, dedekindDist v3Int 1)`, starting at a distinct initial element from `[0, 9, 3, 27]`. -/
theorem isGreedyRemovedPerm_S3_39270 :
    IsGreedyRemovedPerm (fun _ : ℤ ↦ (0 : ℝ)) (dedekindDist v3Int 1) 1 S3 [3, 9, 27, 0] := by
  refine isGreedyRemovedPerm_S3_step 3 9 27 0 (by decide) (by decide) ?_
  rw [removedDist_v3Int_39_0, removedDist_v3Int_39_27]

/-- Concrete greedy-increment invariance witness at `j = 2` for `[0, 9, 3, 27]` and
`[3, 9, 27, 0]` on `(ℤ, Ideal.span {(3 : ℤ)}, h = 1, r = 1)`. -/
theorem witness_dedekind_int3_increment :
    let c₁ : List ℤ := [0, 9, 3, 27]
    let c₂ : List ℤ := [3, 9, 27, 0]
    removedDist (dedekindDist v3Int 1) 1 ({0, 9} : Finset ℤ) 3 = -1 ∧
      removedDist (dedekindDist v3Int 1) 1 (c₁.take 2).toFinset c₁[2] =
        removedDist (dedekindDist v3Int 1) 1 (c₂.take 2).toFinset c₂[2] := by
  refine ⟨removedDist_v3Int_09_3, ?_⟩
  exact dedekind_removed_greedy_increment_invariant isGreedyRemovedPerm_S3_09327
    isGreedyRemovedPerm_S3_39270 (j := 2) (by decide) (by decide)

/-- The `3`-element prefix `{0, 9, 3}` has maximum `1`-removed perimeter in `S3` under
`(w ≡ 0, dedekindDist v3Int 1)`. -/
theorem hasMaxRemovedPerim_S3_093 :
    HasMaxRemovedPerim (fun _ : ℤ ↦ (0 : ℝ)) (dedekindDist v3Int 1) 1 S3 {0, 9, 3} := by
  simpa [Finset.insert_comm] using
    dedekind_greedy_hasMaxRemovedPerim isGreedyRemovedPerm_S3_09327 (k := 3) (by decide)

/-- `{0, 9, 27}` fails `HasMaxRemovedPerim` in `S3` under `(w ≡ 0, dedekindDist v3Int 1)`. -/
theorem not_hasMaxRemovedPerim_S3_0927 :
    ¬ HasMaxRemovedPerim (fun _ : ℤ ↦ (0 : ℝ)) (dedekindDist v3Int 1) 1 S3 {0, 9, 27} := by
  have hUT : IsUltraTriple ℤ (dedekindDist v3Int 1) := isUltraTriple_dedekindDist v3Int 1
  intro hmax
  have hle := (hasMaxRemovedPerim_iff (fun _ : ℤ ↦ (0 : ℝ)) (dedekindDist v3Int 1) 1 S3
    {0, 9, 27}).mp hmax |>.2 {0, 9, 3} (by decide) (by decide)
  have hset1 : ({0, 9, 27} : Finset ℤ) = insert 27 {0, 9} := by decide
  have hset2 : ({0, 9, 3} : Finset ℤ) = insert 3 {0, 9} := by decide
  rw [hset1, hset2] at hle
  rw [removedSetPerim_insert _ _ 1 (by decide : (27 : ℤ) ∉ ({0, 9} : Finset ℤ)),
    removedSetPerim_insert _ _ 1 (by decide : (3 : ℤ) ∉ ({0, 9} : Finset ℤ)),
    removedDist_v3Int_09_27, removedDist_v3Int_09_3] at hle
  linarith

/-- Joint non-vacuity witness on `(ℤ, Ideal.span {(3 : ℤ)})` with `S3 = {0, 3, 9, 27}`, `h = 1`,
`r = 1`, and `w ≡ 0`, witnessing two distinct greedy permutations starting at different elements,
their invariant `j = 2` increment `-1`, a maximizing `3`-subset `{0, 9, 3}`, and a non-maximizing
`3`-subset `{0, 9, 27}`. -/
theorem witness_dedekind_int3_joint :
    let c₁ : List ℤ := [0, 9, 3, 27]
    let c₂ : List ℤ := [3, 9, 27, 0]
    c₁ ≠ c₂ ∧
      IsGreedyRemovedPerm (fun _ : ℤ ↦ (0 : ℝ)) (dedekindDist v3Int 1) 1 S3 c₁ ∧
      IsGreedyRemovedPerm (fun _ : ℤ ↦ (0 : ℝ)) (dedekindDist v3Int 1) 1 S3 c₂ ∧
      removedDist (dedekindDist v3Int 1) 1 ({0, 9} : Finset ℤ) 3 = -1 ∧
      removedDist (dedekindDist v3Int 1) 1 (c₁.take 2).toFinset c₁[2] =
        removedDist (dedekindDist v3Int 1) 1 (c₂.take 2).toFinset c₂[2] ∧
      HasMaxRemovedPerim (fun _ : ℤ ↦ (0 : ℝ)) (dedekindDist v3Int 1) 1 S3 {0, 9, 3} ∧
      ¬ HasMaxRemovedPerim (fun _ : ℤ ↦ (0 : ℝ)) (dedekindDist v3Int 1) 1 S3 {0, 9, 27} :=
  ⟨by decide, isGreedyRemovedPerm_S3_09327, isGreedyRemovedPerm_S3_39270,
    witness_dedekind_int3_increment.1, witness_dedekind_int3_increment.2,
    hasMaxRemovedPerim_S3_093, not_hasMaxRemovedPerim_S3_0927⟩

end Int3Witness

end Papers.arxiv_2309_10104.UltraTriple
