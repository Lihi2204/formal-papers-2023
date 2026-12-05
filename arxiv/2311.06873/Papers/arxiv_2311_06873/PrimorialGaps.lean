module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Brown, "Distance between consecutive
   elements of the multiplicative group of integers modulo $n$", arXiv:2311.06873,
   https://arxiv.org/abs/2311.06873v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06873.Defs
public import Papers.arxiv_2311_06873.GeneralCounting
public import Papers.arxiv_2311_06873.SquarefreeUnits
public import Papers.arxiv_2311_06873.MainFormula
import PaperLib.NumberTheory.Jacobsthal.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Primorial Gap Formulas and Coefficient-Sum Identities

Formalization of Remark `rmk:even`, the `p`-independence of `primorialGapCoeff`, Section 4.1
(`eq:K2P`–`eq:K14P`) plus `D = 16, 18, 20` from Appendix A, and Section 4.2 (`prop:sum_coeffs`)
of Steven Brown, *Distance between consecutive elements of the multiplicative group of integers
modulo $n$* (`arXiv:2311.06873`):

* Vanishing of `kappa T (unitSet P)` when `2 ∣ P` and `T` has an odd canonical representative, and
  a large-`a` counterexample at `p = 5, P = 30, a = 12` showing that `a < p` is necessary in
  `eq:kappa_for_pairs`.
* Definition of `subPrimorial`, `evenMid`, and `evenGapCoeff`, and proof that
  `primorialGapCoeff a j P {0, 2 * a}` equals `evenGapCoeff a j` independently of `P` and `p`.
* Explicit closed-form formulas for `gapCountK D (primorial p)` for `D = 2, 4, ..., 20`.
* Repaired forms of `prop:sum_coeffs` via `arithGapCount` (`a ≥ 2`) and `gapCountK` (`a ≥ 5`),
  together with explicit counterexamples at `D = 4, 6, 8`.

All definitions and theorems are verified under standard Lean axioms.
-/

namespace Papers.arxiv_2311_06873

public section

/-! ### Odd-representative vanishing for `kappa` and large-`a` pair counterexample -/

/-- If `2 ∣ P` and a configuration `T ⊆ ZMod P` contains an element with an odd canonical
representative, then `kappa T (unitSet P) = 0`. -/
theorem kappa_unitSet_eq_zero_of_exists_odd {P : ℕ} [NeZero P] (hP2 : 2 ∣ P)
    {T : Finset (ZMod P)} (hT : IsConfiguration T) (hodd : ∃ t ∈ T, Odd t.val) :
    kappa T (unitSet P) = 0 :=
  Nat.eq_zero_of_le_zero
    ((kappa_le_nu T (unitSet P)).trans_eq (nu_unitSet_eq_zero_of_exists_odd hP2 hT hodd))

/-- Counterexample showing that `a < p` (and the complementary-arc condition) is also needed in
`eq:kappa_for_pairs`: at `p = 5`, `P = 30 = primorial 5`, and `a = 12` (`T = {0, 24}`),
`gapCountK 24 30 = 2`, whereas the literal `eq:kappa_for_pairs` alternating sum vanishes. -/
theorem eq_kappa_for_pairs_counterexample_large_a :
    Nat.Prime 5 ∧ primorial 5 = 30 ∧ 0 < (12 : ℕ) ∧ 2 ≤ (12 : ℕ) ∧ 2 * (12 : ℕ) < 30 ∧
      gapCountK (2 * 12) 30 = 2 ∧
      (∑ k ∈ Finset.Icc 2 (12 + 1),
        primorialGapCoeff 12 (k - 2) 30 ({0, ((2 * 12 : ℕ) : ZMod 30)} : Finset (ZMod 30)) *
          ∏ q ∈ (Finset.Ioc 12 5).filter Nat.Prime, ((q : ℤ) - k)) = 0 ∧
      (gapCountK (2 * 12) 30 : ℤ) ≠
        ∑ k ∈ Finset.Icc 2 (12 + 1),
          primorialGapCoeff 12 (k - 2) 30 ({0, ((2 * 12 : ℕ) : ZMod 30)} : Finset (ZMod 30)) *
            ∏ q ∈ (Finset.Ioc 12 5).filter Nat.Prime, ((q : ℤ) - k) := by
  have hp5 : Nat.Prime 5 := by decide
  have hprim5 : primorial 5 = 30 := by decide
  rcases thm_cccf_counterexample_thirty with ⟨_, _, _, _, _, hkappa, hfwd, _⟩
  have hgap : gapCountK (2 * 12) 30 = 2 := by rw [gapCountK_def]; exact hkappa
  have hrhs :
      (∑ k ∈ Finset.Icc 2 (12 + 1),
        primorialGapCoeff 12 (k - 2) 30 ({0, ((2 * 12 : ℕ) : ZMod 30)} : Finset (ZMod 30)) *
          ∏ q ∈ (Finset.Ioc 12 5).filter Nat.Prime, ((q : ℤ) - k)) = 0 := by
    rw [← arithGapCount_primorial_eq_sum hp5 hprim5.symm (by omega : 2 ≤ 12)
      (by omega : 2 * 12 < 30), arithGapCount_eq_fwdKappa (by omega : 2 * 12 < 30),
      show (2 * 12 : ℕ) = 24 from rfl, Nat.cast_ofNat, hfwd, Nat.cast_zero]
  refine ⟨hp5, hprim5, by omega, by omega, by omega, hgap, hrhs, ?_⟩
  rw [hgap, hrhs]; decide

/-! ### `subPrimorial`, `evenMid`, `evenGapCoeff`, and `p`-independence -/

/-- The product of all primes at most `a`. -/
def subPrimorial (a : ℕ) : ℕ :=
  ∏ q ∈ (Finset.Iic a).filter Nat.Prime, q

/-- Definitional unfolding of `subPrimorial`. -/
theorem subPrimorial_def (a : ℕ) :
    subPrimorial a = ∏ q ∈ (Finset.Iic a).filter Nat.Prime, q := by rfl

/-- `subPrimorial a` coincides with Mathlib's `primorial a`. -/
theorem subPrimorial_eq_primorial (a : ℕ) : subPrimorial a = primorial a := by
  rw [subPrimorial_def, ← primeFactors_primorial_eq a, primeFactors_primorial,
    ← primorial_eq_prod_primesLE]

/-- `subPrimorial a` is strictly positive for every `a : ℕ`. -/
theorem subPrimorial_pos (a : ℕ) : 0 < subPrimorial a :=
  subPrimorial_eq_primorial a ▸ primorial_pos a

/-- `subPrimorial a` is nonzero for every `a : ℕ`. -/
theorem subPrimorial_ne_zero (a : ℕ) : subPrimorial a ≠ 0 := (subPrimorial_pos a).ne'

/-- Scoped `NeZero` instance for `subPrimorial a`. -/
scoped instance instNeZeroSubPrimorial (a : ℕ) : NeZero (subPrimorial a) :=
  ⟨subPrimorial_ne_zero a⟩

/-- `subPrimorial a` is squarefree for every `a : ℕ`. -/
theorem squarefree_subPrimorial (a : ℕ) : Squarefree (subPrimorial a) :=
  subPrimorial_eq_primorial a ▸ squarefree_primorial a

/-- The prime factors of `subPrimorial a` are the primes at most `a`. -/
theorem primeFactors_subPrimorial (a : ℕ) :
    (subPrimorial a).primeFactors = (Finset.Iic a).filter Nat.Prime :=
  subPrimorial_eq_primorial a ▸ primeFactors_primorial_eq a

/-- `2` divides `subPrimorial a` whenever `2 ≤ a`. -/
theorem two_dvd_subPrimorial {a : ℕ} (ha : 2 ≤ a) : 2 ∣ subPrimorial a :=
  subPrimorial_eq_primorial a ▸ Nat.prime_two.dvd_primorial_iff.mpr ha

/-- Existence of a greatest prime at most `a` for every `a ≥ 2`. -/
theorem exists_greatest_prime_le {a : ℕ} (ha : 2 ≤ a) :
    ∃ q : ℕ, q.Prime ∧ q ≤ a ∧ ∀ r, r.Prime → r ≤ a → r ≤ q := by
  let S : Finset ℕ := (Finset.Iic a).filter Nat.Prime
  have hne : S.Nonempty := ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ha, Nat.prime_two⟩⟩
  exact ⟨S.max' hne, (Finset.mem_filter.mp (S.max'_mem hne)).2,
    Finset.mem_Iic.mp (Finset.mem_filter.mp (S.max'_mem hne)).1, fun r hr hra ↦
      S.le_max' r (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hra, hr⟩)⟩

/-- If `q` is at most `a` and bounds all primes at most `a`, then `subPrimorial a = primorial q`.
-/
theorem subPrimorial_eq_primorial_of_greatest_prime {a q : ℕ}
    (hqa : q ≤ a) (hmax : ∀ r, r.Prime → r ≤ a → r ≤ q) :
    subPrimorial a = primorial q := by
  rw [subPrimorial_def, primorial_eq_prod_primesLE, ← primeFactors_primorial,
    primeFactors_primorial_eq]
  refine Finset.prod_congr (Finset.ext fun r ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_filter, Finset.mem_Iic]
  exact ⟨fun ⟨hra, hr⟩ ↦ ⟨hmax r hr hra, hr⟩, fun ⟨hrq, hr⟩ ↦ ⟨le_trans hrq hqa, hr⟩⟩

/-- The set `{2, 4, ..., 2 * (a - 1)}` of strictly interior even offsets below `2 * a`. -/
def evenMid (a : ℕ) : Finset ℕ := (Finset.Ico 1 a).image (2 * ·)

/-- Definitional unfolding of `evenMid`. -/
theorem evenMid_def (a : ℕ) : evenMid a = (Finset.Ico 1 a).image (2 * ·) := by rfl

/-- Membership characterization for `evenMid a`. -/
@[simp]
theorem mem_evenMid_iff {a m : ℕ} : m ∈ evenMid a ↔ Even m ∧ 0 < m ∧ m < 2 * a := by
  simp only [evenMid_def, Finset.mem_image, Finset.mem_Ico, even_iff_exists_two_mul]
  exact ⟨fun ⟨k, hk, heq⟩ ↦ ⟨⟨k, heq.symm⟩, by omega, by omega⟩,
    fun ⟨⟨k, hk⟩, _, _⟩ ↦ ⟨k, ⟨by omega, by omega⟩, hk.symm⟩⟩

/-- The cardinality of `evenMid a` is `a - 1`. -/
theorem card_evenMid (a : ℕ) : (evenMid a).card = a - 1 := by
  rw [evenMid_def, Finset.card_image_of_injective _ (mul_right_injective₀ (by decide)),
    Nat.card_Ico]

/-- The `p`-independent combinatorial expression for `primorialGapCoeff a j P {0, 2 * a}`. -/
def evenGapCoeff (a j : ℕ) : ℤ :=
  (-1 : ℤ) ^ j *
    ∑ x ∈ (Finset.range (subPrimorial a)).filter
        (fun x ↦ Nat.Coprime x (subPrimorial a) ∧ Nat.Coprime (x + 2 * a) (subPrimorial a)),
      ((((evenMid a).filter fun y ↦ Nat.Coprime (x + y) (subPrimorial a)).card).choose j : ℤ)

/-- Definitional unfolding of `evenGapCoeff`. -/
theorem evenGapCoeff_def (a j : ℕ) :
    evenGapCoeff a j =
      (-1 : ℤ) ^ j *
        ∑ x ∈ (Finset.range (subPrimorial a)).filter
            (fun x ↦ Nat.Coprime x (subPrimorial a) ∧ Nat.Coprime (x + 2 * a) (subPrimorial a)),
          ((((evenMid a).filter fun y ↦
            Nat.Coprime (x + y) (subPrimorial a)).card).choose j : ℤ) := by rfl

private theorem filter_prime_Iic_subset_primeFactors_primorial {a p : ℕ} (hap : a ≤ p) :
    (Finset.Iic a).filter Nat.Prime ⊆ (primorial p).primeFactors := by
  rw [primeFactors_primorial_eq]
  intro q hq; rcases Finset.mem_filter.mp hq with ⟨hqa, hqp⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp hqa) hap), hqp⟩

private theorem two_mul_lt_primorial_of_prime_lt {p a : ℕ} (hp : p.Prime)
    (ha : 2 ≤ a) (hap : a < p) : 2 * a < primorial p := by
  by_cases hp3 : p = 3
  · have ha2 : a = 2 := by omega
    subst hp3 ha2; decide
  · have hp5 : 5 ≤ p := by
      have := hp.two_le; have : p ≠ 4 := fun h ↦ absurd (h ▸ hp) (by decide); omega
    have hL := two_mul_add_jacobsthal_primorial_lt hp hp5 hap; omega

private theorem image_val_image_natCast_eq {P : ℕ} {Y : Finset ℕ}
    (hY : ∀ y ∈ Y, y < P) :
    (Y.image (Nat.cast : ℕ → ZMod P)).image ZMod.val = Y := by
  ext y; simp only [Finset.mem_image]
  exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ by rwa [← h, ZMod.val_natCast_of_lt (hY u hu)],
    fun hy ↦ ⟨(y : ZMod P), ⟨y, hy, rfl⟩, ZMod.val_natCast_of_lt (hY y hy)⟩⟩

private theorem mem_unitSet_add_iff_coprime {Q : ℕ} [NeZero Q] {x : ZMod Q} {y : ℕ} :
    x + (y : ZMod Q) ∈ unitSet Q ↔ Nat.Coprime (x.val + y) Q := by
  rw [mem_unitSet_iff]
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Nat.cast_add]
  rw [ZMod.isUnit_iff_coprime]

private theorem sum_zmod_eq_sum_range {Q : ℕ} [NeZero Q] (g : ℕ → ℤ) :
    ∑ x : ZMod Q, g x.val = ∑ k ∈ Finset.range Q, g k :=
  Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ Finset.mem_range.mpr (ZMod.val_lt x))
    (fun _ _ _ _ h ↦ ZMod.val_injective Q h)
    (fun k hk ↦ ⟨(k : ZMod Q), Finset.mem_univ _,
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
    (fun _ _ ↦ rfl)

/-- Independence of `primorialGapCoeff a j P {0, 2 * a}` from the modulus `P`: for every
`P` divisible by all primes at most `a` with `2 ≤ a` and `2 * a < P`, it equals `evenGapCoeff a j`.
-/
theorem primorialGapCoeff_eq_evenGapCoeff {P a j : ℕ} [NeZero P]
    (hsub : (Finset.Iic a).filter Nat.Prime ⊆ P.primeFactors) (ha : 2 ≤ a) (h2aP : 2 * a < P) :
    primorialGapCoeff a j P ({0, ((2 * a : ℕ) : ZMod P)} : Finset (ZMod P)) =
      evenGapCoeff a j := by
  set T : Finset (ZMod P) := {0, ((2 * a : ℕ) : ZMod P)}
  set Q : ℕ := subPrimorial a
  have hpf_eq : P.primeFactors.filter (· ≤ a) = Q.primeFactors := by
    rw [primeFactors_subPrimorial]; ext q; simp only [Finset.mem_filter, Finset.mem_Iic]
    exact ⟨fun ⟨hq, hqa⟩ ↦ ⟨hqa, Nat.prime_of_mem_primeFactors hq⟩,
      fun ⟨hqa, hqp⟩ ↦ ⟨hsub (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hqa, hqp⟩), hqa⟩⟩
  have h2memQ : 2 ∈ Q.primeFactors := by
    rw [primeFactors_subPrimorial]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ha, Nat.prime_two⟩
  have hT : IsConfiguration T := isConfiguration_iff.mpr (by simp [T])
  have himg_val {Y : Finset ℕ} (hY : Y ⊆ evenMid a) :
      (Y.image (Nat.cast : ℕ → ZMod P)).image ZMod.val = Y :=
    image_val_image_natCast_eq fun y hy ↦ lt_trans (mem_evenMid_iff.mp (hY hy)).2.2 h2aP
  have hcard_img {Y : Finset ℕ} (hY : Y ⊆ evenMid a) :
      (Y.image (Nat.cast : ℕ → ZMod P)).card = Y.card := by
    rw [← Finset.card_image_of_injective _ (ZMod.val_injective P), himg_val hY]
  let f : Finset (ZMod P) → ℤ := fun X ↦
    (-1 : ℤ) ^ X.card *
      ∏ q ∈ Q.primeFactors, ((q : ℤ) - ((configModDivisor q (T ∪ X)).card : ℤ))
  let E_j : Finset (Finset (ZMod P)) :=
    ((configCompl T).powersetCard j).filter (fun X ↦ ∀ x ∈ X, Even x.val)
  have hfilt : primorialGapCoeff a j P T = ∑ X ∈ E_j, f X := by
    rw [primorialGapCoeff_def, show
      (∑ X ∈ (configCompl T).powersetCard j,
        (-1 : ℤ) ^ X.card * ∏ q ∈ P.primeFactors.filter (· ≤ a),
          ((q : ℤ) - ((configModDivisor q (T ∪ X)).card : ℤ))) =
        ∑ X ∈ (configCompl T).powersetCard j, f X from
      Finset.sum_congr rfl fun X _ ↦ by dsimp only [f]; rw [hpf_eq]]
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun X hX hnot ↦ by
      obtain ⟨x, hxX, hxodd⟩ : ∃ x ∈ X, Odd x.val := by
        by_contra hno; push Not at hno
        exact hnot (Finset.mem_filter.mpr ⟨hX, hno⟩)
      dsimp only [f]
      rw [prod_primeFactors_eq_zero_of_exists_odd h2memQ hT.union_left
        ⟨x, Finset.mem_union_right T hxX, hxodd⟩, mul_zero]).symm
  have hbij :
      ∑ Y ∈ (evenMid a).powersetCard j, (-1 : ℤ) ^ j *
          ((Finset.univ.filter fun x : ZMod Q ↦
            ∀ s ∈ ({0, 2 * a} : Finset ℕ) ∪ Y, x + (s : ZMod Q) ∈ unitSet Q).card : ℤ) =
        ∑ X ∈ E_j, f X := by
    refine Finset.sum_bij (fun Y _ ↦ Y.image (Nat.cast : ℕ → ZMod P)) ?_ ?_ ?_ ?_
    · intro Y hY; rcases Finset.mem_powersetCard.mp hY with ⟨hYsub, hYcard⟩
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨?_, by rw [hcard_img hYsub, hYcard]⟩, fun z hz ↦ ?_⟩
      · intro z hz; rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
        rcases mem_evenMid_iff.mp (hYsub hy) with ⟨_, hy0, hy2a⟩
        rw [mem_configCompl_pair_zero_iff h2aP, ZMod.val_natCast_of_lt (lt_trans hy2a h2aP)]
        exact ⟨hy0, hy2a⟩
      · rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
        rcases mem_evenMid_iff.mp (hYsub hy) with ⟨hyeven, _, hy2a⟩
        rwa [ZMod.val_natCast_of_lt (lt_trans hy2a h2aP)]
    · intro Y₁ hY₁ Y₂ hY₂ heq
      rw [← himg_val (Finset.mem_powersetCard.mp hY₁).1, heq,
        himg_val (Finset.mem_powersetCard.mp hY₂).1]
    · intro X hX; rcases Finset.mem_filter.mp hX with ⟨hXmem, hXeven⟩
      rcases Finset.mem_powersetCard.mp hXmem with ⟨hXsub, hXcard⟩
      refine ⟨X.image ZMod.val, Finset.mem_powersetCard.mpr ⟨fun m hm ↦ ?_,
          by rw [Finset.card_image_of_injective X (ZMod.val_injective P), hXcard]⟩, ?_⟩
      · rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
        rcases (mem_configCompl_pair_zero_iff h2aP).mp (hXsub hx) with ⟨hx0, hx2a⟩
        exact mem_evenMid_iff.mpr ⟨hXeven x hx, hx0, hx2a⟩
      · ext z; simp only [Finset.mem_image]
        exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ by simpa [← h] using hx,
          fun hz ↦ ⟨z.val, ⟨z, hz, rfl⟩, ZMod.natCast_zmod_val z⟩⟩
    · intro Y hY; rcases Finset.mem_powersetCard.mp hY with ⟨hYsub, hYcard⟩
      let S : Finset ℕ := {0, 2 * a} ∪ Y
      have hT_img : T = ({0, 2 * a} : Finset ℕ).image (Nat.cast : ℕ → ZMod P) := by
        ext z; simp [T]
      symm; dsimp only [f]
      rw [hcard_img hYsub, hYcard, hT_img, ← Finset.image_union]
      congr 1
      have hprod :
          (∏ q ∈ Q.primeFactors,
              ((q : ℤ) - ((configModDivisor q (S.image (Nat.cast : ℕ → ZMod P))).card : ℤ))) =
            ((∏ q ∈ Q.primeFactors, (q - (S.image (Nat.cast : ℕ → ZMod q)).card) : ℕ) : ℤ) := by
        rw [Nat.cast_prod]
        refine Finset.prod_congr rfl fun q hq ↦ ?_
        have hqP : q ∈ P.primeFactors := (Finset.mem_filter.mp (hpf_eq.symm ▸ hq)).1
        let _ : NeZero q := ⟨(Nat.prime_of_mem_primeFactors hq).ne_zero⟩
        rw [configModDivisor_image_natCast (Nat.dvd_of_mem_primeFactors hqP) S]
        exact (Nat.cast_sub <| by
          simpa [ZMod.card] using Finset.card_le_univ (S.image (Nat.cast : ℕ → ZMod q))).symm
      rw [hprod, ← card_filter_add_mem_unitSet_of_squarefree (squarefree_subPrimorial a) S]
  rw [hfilt, ← hbij, ← Finset.mul_sum, evenGapCoeff_def]
  congr 1
  have hswap :
      (∑ Y ∈ (evenMid a).powersetCard j,
          ((Finset.univ.filter fun x : ZMod Q ↦
            ∀ s ∈ ({0, 2 * a} : Finset ℕ) ∪ Y, x + (s : ZMod Q) ∈ unitSet Q).card : ℤ)) =
        ∑ x : ZMod Q, if Nat.Coprime x.val Q ∧ Nat.Coprime (x.val + 2 * a) Q then
          ((((evenMid a).filter fun y ↦ Nat.Coprime (x.val + y) Q).card).choose j : ℤ)
          else 0 := by
    conv_lhs =>
      arg 2; ext Y
      simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        mem_unitSet_add_iff_coprime]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · have hiff (Y : Finset ℕ) :
          (∀ s ∈ ({0, 2 * a} : Finset ℕ) ∪ Y, Nat.Coprime (x.val + s) Q) ↔
            ∀ y ∈ Y, Nat.Coprime (x.val + y) Q :=
        ⟨fun h y hy ↦ h y (Finset.mem_union_right _ hy), fun h s hs ↦ by
          rcases Finset.mem_union.mp hs with hs0 | hsY
          · rcases Finset.mem_insert.mp hs0 with rfl | hs2a
            · simpa using hx.1
            · rw [Finset.mem_singleton.mp hs2a]; exact hx.2
          · exact h s hsY⟩
      have hpow :
          ((evenMid a).powersetCard j).filter
              (fun Y : Finset ℕ ↦ ∀ y ∈ Y, Nat.Coprime (x.val + y) Q) =
            ((evenMid a).filter fun y ↦ Nat.Coprime (x.val + y) Q).powersetCard j := by
        ext Y; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨fun _ hy ↦ ⟨h1 hy, h3 _ hy⟩, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨fun _ hy ↦ (h1 hy).1, h2⟩, fun _ hy ↦ (h1 hy).2⟩⟩
      calc (∑ Y ∈ (evenMid a).powersetCard j,
              if ∀ s ∈ ({0, 2 * a} : Finset ℕ) ∪ Y, Nat.Coprime (x.val + s) Q
              then (1 : ℤ) else 0)
          = ∑ Y ∈ (evenMid a).powersetCard j,
              if ∀ y ∈ Y, Nat.Coprime (x.val + y) Q then (1 : ℤ) else 0 :=
            Finset.sum_congr rfl fun Y _ ↦ by simp only [hiff Y]
        _ = _ := by
            rw [← Finset.sum_filter (p := fun Y : Finset ℕ ↦ ∀ y ∈ Y, Nat.Coprime (x.val + y) Q),
              Finset.sum_const, nsmul_eq_mul, mul_one, hpow, Finset.card_powersetCard]
    · refine Finset.sum_eq_zero fun Y _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ?_ hx
      exact ⟨by simpa using h 0 (by simp), h (2 * a) (by simp)⟩
  rw [hswap, sum_zmod_eq_sum_range (fun k ↦
      if Nat.Coprime k Q ∧ Nat.Coprime (k + 2 * a) Q then
        ((((evenMid a).filter fun y ↦ Nat.Coprime (k + y) Q).card).choose j : ℤ) else 0),
    ← Finset.sum_filter]

/-- Specialization of `primorialGapCoeff_eq_evenGapCoeff` to `P = primorial p` for any prime `p`
and `2 ≤ a < p`. -/
theorem primorialGapCoeff_primorial_eq_evenGapCoeff {p P a j : ℕ} [NeZero P] (hp : p.Prime)
    (hP : P = primorial p) (ha : 2 ≤ a) (hap : a < p) :
    primorialGapCoeff a j P ({0, ((2 * a : ℕ) : ZMod P)} : Finset (ZMod P)) =
      evenGapCoeff a j :=
  primorialGapCoeff_eq_evenGapCoeff
    (hP ▸ filter_prime_Iic_subset_primeFactors_primorial (le_of_lt hap)) ha
    (hP ▸ two_mul_lt_primorial_of_prime_lt hp ha hap)

/-! ### Explicit closed-form formulas for `D = 2, 4, ..., 20` -/

private theorem filter_prime_Ioc_eq_Icc {a pStar p : ℕ} (hap : a < pStar)
    (hcomp : ∀ r, a < r → r < pStar → ¬ r.Prime) :
    (Finset.Ioc a p).filter Nat.Prime = (Finset.Icc pStar p).filter Nat.Prime := by
  ext q; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
  exact ⟨fun ⟨⟨haq, hqp⟩, hq⟩ ↦ ⟨⟨by by_contra hlt; exact hcomp q haq (by omega) hq, hqp⟩, hq⟩,
    fun ⟨⟨_, hqp⟩, hq⟩ ↦ ⟨⟨by omega, hqp⟩, hq⟩⟩

private theorem arithGapCount_eq_of_eq {D P Q : ℕ} [NeZero P] [NeZero Q] (h : P = Q) :
    arithGapCount D P = arithGapCount D Q := by subst h; congr 1

private theorem gapCountK_eq_of_eq {D P Q : ℕ} [NeZero P] [NeZero Q] (h : P = Q) :
    gapCountK D P = gapCountK D Q := by subst h; congr 1

private theorem prod_sub_two_natCast (p : ℕ) :
    ((∏ q ∈ (Finset.Icc 3 p).filter Nat.Prime, (q - 2) : ℕ) : ℤ) =
      ∏ q ∈ (Finset.Icc 3 p).filter Nat.Prime, ((q : ℤ) - 2) := by
  rw [Nat.cast_prod]
  exact Finset.prod_congr rfl fun q hq ↦
    Nat.cast_sub (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; omega)

/-- Explicit formula for `gapCountK 2 (primorial p)` over `ℕ`, valid for all primes `p`
(`eq:K2P`). -/
theorem gapCountK_two_primorial_nat {p : ℕ} (hp : p.Prime) :
    gapCountK 2 (primorial p) = ∏ q ∈ (Finset.Icc 3 p).filter Nat.Prime, (q - 2) := by
  by_cases hp2 : p = 2
  · subst hp2
    have hu : unitSet 2 = ({1} : Finset (ZMod 2)) := by rw [unitSet_def]; decide
    rw [gapCountK_eq_of_eq (by decide : primorial 2 = 2),
      show (Finset.Icc 3 2).filter Nat.Prime = ∅ by decide, Finset.prod_empty, gapCountK_def,
      show ({0, ((2 : ℕ) : ZMod 2)} : Finset (ZMod 2)) = {0} by decide,
      kappa_def, consecCore_singleton_zero, hu]
    decide
  · by_cases hp3 : p = 3
    · subst hp3
      have hu : unitSet 6 = ({1, 5} : Finset (ZMod 6)) := by rw [unitSet_def]; decide
      set T : Finset (ZMod 6) := {0, ((2 : ℕ) : ZMod 6)}
      have hconsec : consecCore T (unitSet 6) = {5} :=
        Finset.Subset.antisymm ((by rw [configCore_def, hu]; decide :
            configCore T (unitSet 6) = {5}) ▸ consecCore_subset_configCore T (unitSet 6))
          (Finset.singleton_subset_iff.mpr (mem_consecCore_iff.mpr (by
            rw [show T.image ((5 : ZMod 6) + ·) = unitSet 6 by rw [hu]; decide]
            exact isConsecutive_self (unitSet 6))))
      rw [gapCountK_eq_of_eq (by decide : primorial 3 = 6),
        show (Finset.Icc 3 3).filter Nat.Prime = {3} by decide, Finset.prod_singleton,
        gapCountK_def, kappa_def, hconsec]
      decide
    · have hp5 : 5 ≤ p := by
        have := hp.two_le; have : p ≠ 4 := fun h ↦ absurd (h ▸ hp) (by decide); omega
      set P : ℕ := primorial p
      have hL : 2 * 1 + Nat.jacobsthal P < P :=
        two_mul_add_jacobsthal_primorial_lt hp hp5 (by omega : 1 < p)
      have h2P : 2 < P := by omega
      set T : Finset (ZMod P) := {0, ((2 : ℕ) : ZMod P)}
      have hT : IsConfiguration T := isConfiguration_iff.mpr (by simp [T])
      have h2dvd : 2 ∣ P := Nat.prime_two.dvd_primorial_iff.mpr hp.two_le
      have hfwd_eq : fwdConsecCore T (unitSet P) = configCore T (unitSet P) := by
        refine Finset.Subset.antisymm (fwdConsecCore_subset_configCore T (unitSet P)) fun x hx ↦
          mem_fwdConsecCore_iff.mpr ⟨hx, fun δ hδ hxd ↦ ?_⟩
        rcases (mem_configCompl_pair_zero_iff h2P).mp hδ with ⟨hδ0, hδ2⟩
        have hδeq1 : δ = 1 := ZMod.val_injective P (by
          rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega : 1 < P)]; omega)
        subst hδeq1
        let f := ZMod.castHom h2dvd (ZMod 2)
        have hfx0 : IsUnit (f x) :=
          (mem_unitSet_iff.mp (by simpa using (mem_configCore_iff.mp hx) 0 (by simp [T]))).map f
        have hfx1 : IsUnit (f x + 1) := by
          simpa [map_add, map_one] using (mem_unitSet_iff.mp hxd).map f
        exact (by decide : ∀ y : ZMod 2, ¬ (IsUnit y ∧ IsUnit (y + 1))) (f x) ⟨hfx0, hfx1⟩
      have h2mem : 2 ∈ P.primeFactors := by
        rw [primeFactors_primorial_eq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hp.two_le, Nat.prime_two⟩
      have hTimg : T = ({0, 2} : Finset ℕ).image (Nat.cast : ℕ → ZMod P) := by ext z; simp [T]
      have hmod2 : (configModDivisor 2 T).card = 1 := by
        rw [hTimg, configModDivisor_image_natCast h2dvd]; decide
      have hpf : P.primeFactors.erase 2 = (Finset.Icc 3 p).filter Nat.Prime := by
        rw [primeFactors_primorial_eq]
        ext q; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Iic, Finset.mem_Icc]
        exact ⟨fun ⟨hq2, hqp, hqp'⟩ ↦ ⟨⟨by have := hqp'.two_le; omega, hqp⟩, hqp'⟩,
          fun ⟨⟨_, hqp⟩, hqp'⟩ ↦ ⟨by omega, hqp, hqp'⟩⟩
      rw [gapCountK_def, kappa_def, consecCore_eq_fwdConsecCore_unitSet_of_jacobsthal hT
          ((configLen_pair_zero h2P).symm ▸ hL), hfwd_eq, ← nu_def,
        nu_unitSet_of_squarefree (squarefree_primorial p) T,
        ← Finset.mul_prod_erase P.primeFactors _ h2mem, hmod2, show 2 - 1 = 1 by decide, one_mul,
        hpf]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hqmem := Finset.mem_filter.mp hq
      have h2ltq : 2 < q := by have := (Finset.mem_Icc.mp hqmem.1).1; omega
      have hne02 : (0 : ZMod q) ≠ ((2 : ℕ) : ZMod q) := fun h ↦ by
        have hv := congrArg ZMod.val h
        rw [ZMod.val_zero, ZMod.val_natCast_of_lt h2ltq] at hv; omega
      rw [hTimg, configModDivisor_image_natCast
          (hqmem.2.dvd_primorial_iff.mpr (Finset.mem_Icc.mp hqmem.1).2),
        show ({0, 2} : Finset ℕ).image (Nat.cast : ℕ → ZMod q) = {0, ((2 : ℕ) : ZMod q)} by
          ext z; simp,
        Finset.card_pair hne02]

/-- Explicit integer-valued formula for `gapCountK 2 (primorial p)`, valid for all primes `p`
(`eq:K2P`). -/
theorem gapCountK_two_primorial {p : ℕ} (hp : p.Prime) :
    (gapCountK 2 (primorial p) : ℤ) =
      ∏ q ∈ (Finset.Icc 3 p).filter Nat.Prime, ((q : ℤ) - 2) := by
  rw [gapCountK_two_primorial_nat hp, prod_sub_two_natCast]

/-- Explicit integer-valued formula for `gapCountK 4 (primorial p)`, valid for all primes `p ≥ 3`
(`eq:K4P`). -/
theorem gapCountK_four_primorial {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (gapCountK 4 (primorial p) : ℤ) =
      ∏ q ∈ (Finset.Icc 3 p).filter Nat.Prime, ((q : ℤ) - 2) := by
  have heven20 : evenGapCoeff 2 0 = 1 := by
    simp only [evenGapCoeff_def, subPrimorial_def]; decide
  have hsum := gapCountK_primorial_eq_sum hp rfl (by omega : 2 ≤ 2) (by omega : 2 < p)
  have hk3 : ∏ q ∈ (Finset.Icc 3 p).filter Nat.Prime, ((q : ℤ) - ((3 : ℕ) : ℤ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hp3⟩, by decide⟩)
      (by norm_num)
  have hc0 :
      primorialGapCoeff 2 (2 - 2) (primorial p)
          ({0, ((4 : ℕ) : ZMod (primorial p))} : Finset (ZMod _)) = 1 := by
    rw [show 2 - 2 = 0 from rfl, ← heven20]
    exact primorialGapCoeff_primorial_eq_evenGapCoeff hp rfl (by omega : 2 ≤ 2) (by omega : 2 < p)
  rw [show 2 * 2 = 4 from rfl,
    filter_prime_Ioc_eq_Icc (a := 2) (pStar := 3) (p := p) (by omega) fun _ _ _ ↦ by omega,
    show Finset.Icc 2 (2 + 1) = ({2, 3} : Finset ℕ) by decide, Finset.sum_pair (by decide),
    hk3, mul_zero, add_zero, hc0, one_mul] at hsum
  exact hsum

/-- Explicit formula for `gapCountK 4 (primorial p)` over `ℕ`, valid for all primes `p ≥ 3`
(`eq:K4P`). -/
theorem gapCountK_four_primorial_nat {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    gapCountK 4 (primorial p) = ∏ q ∈ (Finset.Icc 3 p).filter Nat.Prime, (q - 2) :=
  Int.ofNat.inj ((gapCountK_four_primorial hp hp3).trans (prod_sub_two_natCast p).symm)

private theorem sum_Icc_two_add_one (a : ℕ) (f : ℕ → ℤ) :
    ∑ k ∈ Finset.Icc 2 (a + 1), f k = ∑ j ∈ Finset.range a, f (j + 2) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a + 1 + 1 = (a + 1) + 1 from rfl, Finset.sum_Icc_succ_top (by omega), ih,
      Finset.sum_range_succ]

private def polyGapSum (pStar p : ℕ) : List ℤ → ℤ → ℤ
  | [], _ => 0
  | c :: cs, k =>
      c * ∏ q ∈ (Finset.Icc pStar p).filter Nat.Prime, ((q : ℤ) - k) +
        polyGapSum pStar p cs (k + 1)

private theorem sum_range_getD_eq_polyGapSum (pStar p : ℕ) (cs : List ℤ) (k₀ : ℤ) :
    (∑ j ∈ Finset.range cs.length,
        cs.getD j 0 *
          ∏ q ∈ (Finset.Icc pStar p).filter Nat.Prime, ((q : ℤ) - ((j : ℤ) + k₀))) =
      polyGapSum pStar p cs k₀ := by
  induction cs generalizing k₀ with
  | nil => simp [polyGapSum]
  | cons c cs ih =>
    rw [List.length_cons, Finset.sum_range_succ', polyGapSum, List.getD_cons_zero, Nat.cast_zero,
      zero_add, add_comm]
    refine congrArg₂ (· + ·) rfl ?_
    simp only [List.getD_cons_succ, Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ℤ) k₀]
    exact ih (k₀ + 1)

private theorem gapCountK_primorial_of_coeffs {p a pStar : ℕ} (hp : p.Prime)
    (ha : 2 ≤ a) (hap : a < p) (hap' : a < pStar)
    (hcomp : ∀ r, a < r → r < pStar → ¬ r.Prime) (cs : List ℤ) (hcs : cs.length ≤ a)
    (hc : ∀ j ∈ Finset.range a, evenGapCoeff a j = cs.getD j 0) :
    (gapCountK (2 * a) (primorial p) : ℤ) = polyGapSum pStar p cs 2 := by
  rw [gapCountK_primorial_eq_sum hp rfl ha hap, filter_prime_Ioc_eq_Icc hap' hcomp,
    sum_Icc_two_add_one]
  simp_rw [Nat.add_sub_cancel, primorialGapCoeff_primorial_eq_evenGapCoeff hp rfl ha hap,
    Nat.cast_add, Nat.cast_ofNat]
  rw [show (∑ j ∈ Finset.range a,
      evenGapCoeff a j * ∏ q ∈ (Finset.Icc pStar p).filter Nat.Prime, ((q : ℤ) - (↑j + 2))) =
    ∑ j ∈ Finset.range a,
      cs.getD j 0 * ∏ q ∈ (Finset.Icc pStar p).filter Nat.Prime, ((q : ℤ) - (↑j + 2)) from
      Finset.sum_congr rfl fun j hj ↦ by rw [hc j hj],
    ← Finset.sum_subset (Finset.range_mono hcs) fun j _ hnot ↦ by
      have hle : cs.length ≤ j := by have := Finset.mem_range.not.mp hnot; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle, Option.getD_none, zero_mul],
    sum_range_getD_eq_polyGapSum]

/-- Explicit formula for `gapCountK 6 (primorial p)` (`p ≥ 5`, `eq:K6P`). -/
theorem gapCountK_six_primorial {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (gapCountK 6 (primorial p) : ℤ) =
      2 * ∏ q ∈ (Finset.Icc 5 p).filter Nat.Prime, ((q : ℤ) - 2) -
        2 * ∏ q ∈ (Finset.Icc 5 p).filter Nat.Prime, ((q : ℤ) - 3) := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, gapCountK_primorial_of_coeffs (pStar := 5) hp (by omega)
    (by omega) (by omega) (fun r _ _ ↦ by rcases show r = 4 by omega with rfl; decide)
    [2, -2] (by decide) (by simp only [evenGapCoeff_def, subPrimorial_def]; decide)]
  dsimp only [polyGapSum]; norm_num; ring

/-- Explicit formula for `gapCountK 8 (primorial p)` (`p ≥ 5`, `eq:K8P`). -/
theorem gapCountK_eight_primorial {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (gapCountK 8 (primorial p) : ℤ) =
      ∏ q ∈ (Finset.Icc 5 p).filter Nat.Prime, ((q : ℤ) - 2) -
        2 * ∏ q ∈ (Finset.Icc 5 p).filter Nat.Prime, ((q : ℤ) - 3) +
        ∏ q ∈ (Finset.Icc 5 p).filter Nat.Prime, ((q : ℤ) - 4) := by
  rw [show (8 : ℕ) = 2 * 4 from rfl, gapCountK_primorial_of_coeffs (pStar := 5) hp (by omega)
    (by omega) (by omega) (fun _ _ _ ↦ by omega) [1, -2, 1] (by decide)
    (by simp only [evenGapCoeff_def, subPrimorial_def]; decide)]
  dsimp only [polyGapSum]; norm_num; ring

/-- Explicit formula for `gapCountK 10 (primorial p)` (`p ≥ 7`, `eq:K10P`). -/
theorem gapCountK_ten_primorial {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (gapCountK 10 (primorial p) : ℤ) =
      4 * ∏ q ∈ (Finset.Icc 7 p).filter Nat.Prime, ((q : ℤ) - 2) -
        6 * ∏ q ∈ (Finset.Icc 7 p).filter Nat.Prime, ((q : ℤ) - 3) +
        2 * ∏ q ∈ (Finset.Icc 7 p).filter Nat.Prime, ((q : ℤ) - 4) := by
  rw [show (10 : ℕ) = 2 * 5 from rfl, gapCountK_primorial_of_coeffs (pStar := 7) hp (by omega)
    (by omega) (by omega) (fun r _ _ ↦ by rcases show r = 6 by omega with rfl; decide)
    [4, -6, 2] (by decide) (by simp only [evenGapCoeff_def, subPrimorial_def]; decide)]
  dsimp only [polyGapSum]; norm_num; ring

/-- Explicit formula for `gapCountK 12 (primorial p)` (`p ≥ 7`, `eq:K12P`). -/
theorem gapCountK_twelve_primorial {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (gapCountK 12 (primorial p) : ℤ) =
      6 * ∏ q ∈ (Finset.Icc 7 p).filter Nat.Prime, ((q : ℤ) - 2) -
        14 * ∏ q ∈ (Finset.Icc 7 p).filter Nat.Prime, ((q : ℤ) - 3) +
        10 * ∏ q ∈ (Finset.Icc 7 p).filter Nat.Prime, ((q : ℤ) - 4) -
        2 * ∏ q ∈ (Finset.Icc 7 p).filter Nat.Prime, ((q : ℤ) - 5) := by
  rw [show (12 : ℕ) = 2 * 6 from rfl, gapCountK_primorial_of_coeffs (pStar := 7) hp (by omega)
    (by omega) (by omega) (fun _ _ _ ↦ by omega) [6, -14, 10, -2] (by decide)
    (by simp only [evenGapCoeff_def, subPrimorial_def]; decide)]
  dsimp only [polyGapSum]; norm_num; ring

/-- Explicit formula for `gapCountK 14 (primorial p)` (`p ≥ 11`, `eq:K14P`). -/
theorem gapCountK_fourteen_primorial {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    (gapCountK 14 (primorial p) : ℤ) =
      18 * ∏ q ∈ (Finset.Icc 11 p).filter Nat.Prime, ((q : ℤ) - 2) -
        40 * ∏ q ∈ (Finset.Icc 11 p).filter Nat.Prime, ((q : ℤ) - 3) +
        28 * ∏ q ∈ (Finset.Icc 11 p).filter Nat.Prime, ((q : ℤ) - 4) -
        6 * ∏ q ∈ (Finset.Icc 11 p).filter Nat.Prime, ((q : ℤ) - 5) := by
  rw [show (14 : ℕ) = 2 * 7 from rfl, gapCountK_primorial_of_coeffs (pStar := 11) hp (by omega)
    (by omega) (by omega) (fun r _ _ ↦ by
      rcases show r = 8 ∨ r = 9 ∨ r = 10 by omega with rfl | rfl | rfl <;> decide)
    [18, -40, 28, -6] (by decide) (by simp only [evenGapCoeff_def, subPrimorial_def]; decide)]
  dsimp only [polyGapSum]; norm_num; ring

/-- Explicit formula for `gapCountK 16 (primorial p)` (`p ≥ 11`, Appendix A). -/
theorem gapCountK_sixteen_primorial {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    (gapCountK 16 (primorial p) : ℤ) =
      15 * ∏ q ∈ (Finset.Icc 11 p).filter Nat.Prime, ((q : ℤ) - 2) -
        40 * ∏ q ∈ (Finset.Icc 11 p).filter Nat.Prime, ((q : ℤ) - 3) +
        36 * ∏ q ∈ (Finset.Icc 11 p).filter Nat.Prime, ((q : ℤ) - 4) -
        12 * ∏ q ∈ (Finset.Icc 11 p).filter Nat.Prime, ((q : ℤ) - 5) +
        ∏ q ∈ (Finset.Icc 11 p).filter Nat.Prime, ((q : ℤ) - 6) := by
  rw [show (16 : ℕ) = 2 * 8 from rfl, gapCountK_primorial_of_coeffs (pStar := 11) hp (by omega)
    (by omega) (by omega)
    (fun r _ _ ↦ by rcases show r = 9 ∨ r = 10 by omega with rfl | rfl <;> decide)
    [15, -40, 36, -12, 1] (by decide)
    (by simp only [evenGapCoeff_def, subPrimorial_def]; decide)]
  dsimp only [polyGapSum]; norm_num; ring

/-- Explicit formula for `gapCountK 18 (primorial p)` (`p ≥ 11`, Appendix A). -/
theorem gapCountK_eighteen_primorial {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    (gapCountK 18 (primorial p) : ℤ) =
      30 * ∏ q ∈ (Finset.Icc 11 p).filter Nat.Prime, ((q : ℤ) - 2) -
        92 * ∏ q ∈ (Finset.Icc 11 p).filter Nat.Prime, ((q : ℤ) - 3) +
        100 * ∏ q ∈ (Finset.Icc 11 p).filter Nat.Prime, ((q : ℤ) - 4) -
        44 * ∏ q ∈ (Finset.Icc 11 p).filter Nat.Prime, ((q : ℤ) - 5) +
        6 * ∏ q ∈ (Finset.Icc 11 p).filter Nat.Prime, ((q : ℤ) - 6) := by
  rw [show (18 : ℕ) = 2 * 9 from rfl, gapCountK_primorial_of_coeffs (pStar := 11) hp (by omega)
    (by omega) (by omega) (fun r _ _ ↦ by rcases show r = 10 by omega with rfl; decide)
    [30, -92, 100, -44, 6] (by decide)
    (by simp only [evenGapCoeff_def, subPrimorial_def]; decide)]
  dsimp only [polyGapSum]; norm_num; ring

/-- Explicit formula for `gapCountK 20 (primorial p)` (`p ≥ 11`, Appendix A). -/
theorem gapCountK_twenty_primorial {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    (gapCountK 20 (primorial p) : ℤ) =
      20 * ∏ q ∈ (Finset.Icc 11 p).filter Nat.Prime, ((q : ℤ) - 2) -
        78 * ∏ q ∈ (Finset.Icc 11 p).filter Nat.Prime, ((q : ℤ) - 3) +
        116 * ∏ q ∈ (Finset.Icc 11 p).filter Nat.Prime, ((q : ℤ) - 4) -
        80 * ∏ q ∈ (Finset.Icc 11 p).filter Nat.Prime, ((q : ℤ) - 5) +
        24 * ∏ q ∈ (Finset.Icc 11 p).filter Nat.Prime, ((q : ℤ) - 6) -
        2 * ∏ q ∈ (Finset.Icc 11 p).filter Nat.Prime, ((q : ℤ) - 7) := by
  rw [show (20 : ℕ) = 2 * 10 from rfl, gapCountK_primorial_of_coeffs (pStar := 11) hp (by omega)
    (by omega) (by omega) (fun _ _ _ ↦ by omega) [20, -78, 116, -80, 24, -2] (by decide)
    (by simp only [evenGapCoeff_def, subPrimorial_def]; decide)]
  dsimp only [polyGapSum]; norm_num; ring

/-! ### Section 4.2: Sum of coefficients and counterexamples at `D = 4, 6, 8` -/

/-- Exact identity for the sum of `evenGapCoeff a (k - 2)` over `k ∈ [2, a + 1]` in terms of the
arithmetic forward gap count `arithGapCount (2 * a) (subPrimorial a)` (valid for all `a ≥ 2`). -/
theorem sum_evenGapCoeff_eq_arithGapCount {a : ℕ} (ha : 2 ≤ a) :
    ∑ k ∈ Finset.Icc 2 (a + 1), evenGapCoeff a (k - 2) =
      (arithGapCount (2 * a) (subPrimorial a) : ℤ) := by
  set Q : ℕ := subPrimorial a
  set U₀ : Finset ℕ := (Finset.range Q).filter
    fun x ↦ Nat.Coprime x Q ∧ Nat.Coprime (x + 2 * a) Q
  rw [sum_Icc_two_add_one,
    Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_sub_cancel, evenGapCoeff_def, Finset.mul_sum],
    Finset.sum_comm]
  have hinner :
      ∑ x ∈ U₀, ∑ j ∈ Finset.range a,
          (-1 : ℤ) ^ j *
            ((((evenMid a).filter fun y ↦ Nat.Coprime (x + y) Q).card).choose j : ℤ) =
        ∑ x ∈ U₀,
          if ∀ d ∈ Finset.Ioo 0 (2 * a), ¬ Nat.Coprime (x + d) Q then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    set G : Finset ℕ := (evenMid a).filter fun y ↦ Nat.Coprime (x + y) Q
    have hGlt : G.card + 1 ≤ a := by
      have hle : G.card ≤ (evenMid a).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [card_evenMid] at hle; omega
    have hiff : G.card = 0 ↔ ∀ d ∈ Finset.Ioo 0 (2 * a), ¬ Nat.Coprime (x + d) Q := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      refine ⟨fun h d hd hcop ↦ ?_, fun h y hy ↦ ?_⟩
      · rcases Finset.mem_Ioo.mp hd with ⟨hd0, hd2a⟩
        by_cases hdeven : Even d
        · exact h d (Finset.mem_filter.mpr ⟨mem_evenMid_iff.mpr ⟨hdeven, hd0, hd2a⟩, hcop⟩)
        · have hxodd : Odd x := Nat.not_even_iff_odd.mp fun hxeven ↦ Nat.prime_two.not_dvd_one
            ((Finset.mem_filter.mp hx).2.1 ▸
              Nat.dvd_gcd (even_iff_two_dvd.mp hxeven) (two_dvd_subPrimorial ha))
          exact Nat.prime_two.not_dvd_one (hcop ▸ Nat.dvd_gcd
            (even_iff_two_dvd.mp (hxodd.add_odd (Nat.not_even_iff_odd.mp hdeven)))
            (two_dvd_subPrimorial ha))
      · rcases Finset.mem_filter.mp hy with ⟨hyMid, hycop⟩
        rcases mem_evenMid_iff.mp hyMid with ⟨_, hy0, hy2a⟩
        exact h y (Finset.mem_Ioo.mpr ⟨hy0, hy2a⟩) hycop
    rw [← (Finset.sum_subset (Finset.range_mono hGlt) fun j _ hnot ↦ by
        have hgt : G.card < j := by have := Finset.mem_range.not.mp hnot; omega
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]),
      Int.alternating_sum_range_choose]
    simp only [hiff]
  rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  symm
  rw [arithGapCount_def, Finset.card_filter, Nat.cast_sum]
  simp_rw [mem_unitSet_add_iff_coprime, mem_unitSet_iff_coprime, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]
  rw [sum_zmod_eq_sum_range (fun k ↦
      if Nat.Coprime k Q ∧ Nat.Coprime (k + 2 * a) Q ∧
          ∀ d ∈ Finset.Ioo 0 (2 * a), ¬ Nat.Coprime (k + d) Q then (1 : ℤ) else 0),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2; ext x; simp only [U₀, Finset.mem_filter, Finset.mem_range]; tauto

/-- Repaired form of `prop:sum_coeffs` for any `P` divisible by all primes `≤ a` with `2 ≤ a` and
`2 * a < P`, identifying the coefficient sum with `arithGapCount (2 * a) (q#)`. -/
theorem sum_primorialGapCoeff_eq_arithGapCount {P a q : ℕ} [NeZero P]
    (hsub : (Finset.Iic a).filter Nat.Prime ⊆ P.primeFactors) (ha : 2 ≤ a) (h2aP : 2 * a < P)
    (hqa : q ≤ a) (hmax : ∀ r, r.Prime → r ≤ a → r ≤ q) :
    ∑ k ∈ Finset.Icc 2 (a + 1),
        primorialGapCoeff a (k - 2) P ({0, ((2 * a : ℕ) : ZMod P)} : Finset (ZMod P)) =
      (arithGapCount (2 * a) (primorial q) : ℤ) := by
  rw [Finset.sum_congr rfl (fun _ _ ↦ primorialGapCoeff_eq_evenGapCoeff hsub ha h2aP),
    sum_evenGapCoeff_eq_arithGapCount ha,
    arithGapCount_eq_of_eq (subPrimorial_eq_primorial_of_greatest_prime hqa hmax)]

/-- For every `a ≥ 5`, `2 * a + Nat.jacobsthal (subPrimorial a) < subPrimorial a`, proved via
Bertrand's postulate and `four_mul_add_jacobsthal_primorial_lt`. -/
theorem two_mul_add_jacobsthal_subPrimorial_lt {a : ℕ} (ha : 5 ≤ a) :
    2 * a + Nat.jacobsthal (subPrimorial a) < subPrimorial a := by
  obtain ⟨q, hq, hqa, hmax⟩ := exists_greatest_prime_le (by omega : 2 ≤ a)
  have hq5 : 5 ≤ q := hmax 5 (by decide) ha
  obtain ⟨r, hr, hqr, hr2q⟩ := Nat.exists_prime_lt_and_le_two_mul q hq.ne_zero
  have har : a < r := by
    by_contra hle; exact (lt_of_lt_of_le hqr (hmax r hr (by omega))).false
  have h4q := four_mul_add_jacobsthal_primorial_lt hq hq5
  rw [subPrimorial_eq_primorial_of_greatest_prime hqa hmax]; omega

/-- Repaired `prop:sum_coeffs` for `a ≥ 5`: when `p` is prime with `a < p` and `q` is the
greatest prime at most `a`, the sum of `primorialGapCoeff a (k - 2)` equals
`gapCountK (2 * a) (q#)`. -/
theorem sum_primorialGapCoeff_eq_gapCountK {p a q : ℕ} (ha : 5 ≤ a) (hp : p.Prime)
    (hap : a < p) (hqa : q ≤ a) (hmax : ∀ r, r.Prime → r ≤ a → r ≤ q) :
    ∑ k ∈ Finset.Icc 2 (a + 1),
        primorialGapCoeff a (k - 2) (primorial p)
          ({0, ((2 * a : ℕ) : ZMod (primorial p))} : Finset (ZMod (primorial p))) =
      (gapCountK (2 * a) (primorial q) : ℤ) := by
  rw [sum_primorialGapCoeff_eq_arithGapCount
    (filter_prime_Iic_subset_primeFactors_primorial (le_of_lt hap)) (by omega : 2 ≤ a)
    (two_mul_lt_primorial_of_prime_lt hp (by omega) hap) hqa hmax]
  have hLq : 2 * a + Nat.jacobsthal (primorial q) < primorial q := by
    rw [← subPrimorial_eq_primorial_of_greatest_prime hqa hmax]
    exact two_mul_add_jacobsthal_subPrimorial_lt ha
  have h2aq : 2 * a < primorial q := by omega
  rw [gapCountK_def, arithGapCount_eq_fwdKappa h2aq, kappa_def, fwdKappa_def,
    consecCore_eq_fwdConsecCore_unitSet_of_jacobsthal
      (isConfiguration_iff.mpr (Finset.mem_insert_self _ _))
      ((configLen_pair_zero h2aq).symm ▸ hLq)]

private theorem sum_primorialGapCoeff_eq_zero_of_arith {p a q : ℕ} (ha : 2 ≤ a) (hp : p.Prime)
    (hap : a < p) (hqa : q ≤ a) (hmax : ∀ r, r.Prime → r ≤ a → r ≤ q)
    (harith : arithGapCount (2 * a) (primorial q) = 0) :
    ∑ k ∈ Finset.Icc 2 (a + 1),
        primorialGapCoeff a (k - 2) (primorial p)
          ({0, ((2 * a : ℕ) : ZMod (primorial p))} : Finset (ZMod (primorial p))) = 0 := by
  rw [sum_primorialGapCoeff_eq_arithGapCount
    (filter_prime_Iic_subset_primeFactors_primorial (le_of_lt hap)) ha
    (two_mul_lt_primorial_of_prime_lt hp ha hap) hqa hmax, harith, Nat.cast_zero]

/-- Explicit counterexamples to the unconditioned statement of `prop:sum_coeffs` at `D = 4, 6, 8`:
for every prime `p > a`, the coefficient sum `S` evaluates to `0`, whereas
`gapCountK (2 * a) (q#)` equals `1`, `2`, and `1` respectively. -/
theorem prop_sum_coeffs_counterexamples :
    (Nat.Prime 2 ∧ (∀ r, r.Prime → r ≤ 2 → r ≤ 2) ∧ (Nat.Prime 3 ∧ 2 < 3) ∧
      (∀ p, p.Prime → 2 < p →
        ∑ k ∈ Finset.Icc 2 (2 + 1),
          primorialGapCoeff 2 (k - 2) (primorial p)
            ({0, ((2 * 2 : ℕ) : ZMod (primorial p))} : Finset (ZMod (primorial p))) = 0) ∧
      gapCountK 4 (primorial 2) = 1 ∧ (0 : ℤ) ≠ (gapCountK 4 (primorial 2) : ℤ)) ∧
    (Nat.Prime 3 ∧ (∀ r, r.Prime → r ≤ 3 → r ≤ 3) ∧ (Nat.Prime 5 ∧ 3 < 5) ∧
      (∀ p, p.Prime → 3 < p →
        ∑ k ∈ Finset.Icc 2 (3 + 1),
          primorialGapCoeff 3 (k - 2) (primorial p)
            ({0, ((2 * 3 : ℕ) : ZMod (primorial p))} : Finset (ZMod (primorial p))) = 0) ∧
      gapCountK 6 (primorial 3) = 2 ∧ (0 : ℤ) ≠ (gapCountK 6 (primorial 3) : ℤ)) ∧
    (Nat.Prime 3 ∧ (∀ r, r.Prime → r ≤ 4 → r ≤ 3) ∧ (Nat.Prime 5 ∧ 4 < 5) ∧
      (∀ p, p.Prime → 4 < p →
        ∑ k ∈ Finset.Icc 2 (4 + 1),
          primorialGapCoeff 4 (k - 2) (primorial p)
            ({0, ((2 * 4 : ℕ) : ZMod (primorial p))} : Finset (ZMod (primorial p))) = 0) ∧
      gapCountK 8 (primorial 3) = 1 ∧ (0 : ℤ) ≠ (gapCountK 8 (primorial 3) : ℤ)) := by
  have hu2 : unitSet 2 = ({1} : Finset (ZMod 2)) := by rw [unitSet_def]; decide
  have hu6 : unitSet 6 = ({1, 5} : Finset (ZMod 6)) := by rw [unitSet_def]; decide
  have hp2 : primorial 2 = 2 := by decide
  have hp3 : primorial 3 = 6 := by decide
  have hmax4 : ∀ r, r.Prime → r ≤ 4 → r ≤ 3 := fun r hr _ ↦ by
    by_contra hgt; rcases show r = 4 by omega with rfl; exact absurd hr (by decide)
  have hK42 : gapCountK 4 (primorial 2) = 1 := by
    rw [gapCountK_eq_of_eq hp2, gapCountK_def,
      show ({0, ((4 : ℕ) : ZMod 2)} : Finset (ZMod 2)) = {0} by decide,
      kappa_def, consecCore_singleton_zero, hu2]; decide
  have hK66 : gapCountK 6 (primorial 3) = 2 := by
    rw [gapCountK_eq_of_eq hp3, gapCountK_def,
      show ({0, ((6 : ℕ) : ZMod 6)} : Finset (ZMod 6)) = {0} by decide,
      kappa_def, consecCore_singleton_zero, hu6]; decide
  have hK86 : gapCountK 8 (primorial 3) = 1 := by
    rw [gapCountK_eq_of_eq hp3, gapCountK_def,
      show ({0, ((8 : ℕ) : ZMod 6)} : Finset (ZMod 6)) = {0, ((2 : ℕ) : ZMod 6)} by decide,
      ← gapCountK_def, ← gapCountK_eq_of_eq hp3, gapCountK_two_primorial_nat Nat.prime_three]
    decide
  refine ⟨⟨Nat.prime_two, fun _ _ hra ↦ hra, ⟨Nat.prime_three, by decide⟩,
      fun p hp hp2' ↦ sum_primorialGapCoeff_eq_zero_of_arith (by omega) hp hp2'
        le_rfl (fun _ _ hra ↦ hra) (by rw [show 2 * 2 = 4 from rfl,
          arithGapCount_eq_of_eq hp2, arithGapCount_def, hu2]; decide),
      hK42, by rw [hK42]; decide⟩,
    ⟨Nat.prime_three, fun _ _ hra ↦ hra, ⟨by decide, by decide⟩,
      fun p hp hp3' ↦ sum_primorialGapCoeff_eq_zero_of_arith (by omega) hp hp3'
        le_rfl (fun _ _ hra ↦ hra) (by rw [show 2 * 3 = 6 from rfl,
          arithGapCount_eq_of_eq hp3, arithGapCount_def, hu6]; decide),
      hK66, by rw [hK66]; decide⟩,
    ⟨Nat.prime_three, hmax4, ⟨by decide, by decide⟩,
      fun p hp hp4' ↦ sum_primorialGapCoeff_eq_zero_of_arith (by omega) hp hp4'
        (by omega) hmax4 (by rw [show 2 * 4 = 8 from rfl,
          arithGapCount_eq_of_eq hp3, arithGapCount_def, hu6]; decide),
      hK86, by rw [hK86]; decide⟩⟩

/-- Unconditional non-degenerate witness for `sum_primorialGapCoeff_eq_gapCountK` at
`a = 5`, `p = 7`, and `q = 5`. -/
theorem sum_primorialGapCoeff_eq_gapCountK_witness :
    5 ≤ (5 : ℕ) ∧ Nat.Prime 7 ∧ (5 : ℕ) < 7 ∧ Nat.Prime 5 ∧ (5 : ℕ) ≤ 5 ∧
      (∀ r, r.Prime → r ≤ 5 → r ≤ 5) ∧
      (∑ k ∈ Finset.Icc 2 (5 + 1),
        primorialGapCoeff 5 (k - 2) (primorial 7)
          ({0, ((2 * 5 : ℕ) : ZMod (primorial 7))} : Finset (ZMod (primorial 7)))) = 0 ∧
      gapCountK (2 * 5) (primorial 5) = 0 := by
  have hp5 : Nat.Prime 5 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hprim5 : primorial 5 = 30 := by decide
  have hL : 2 * 5 + Nat.jacobsthal 30 < 30 := by
    rw [Nat.jacobsthal_thirty]
    decide
  have hgap : gapCountK (2 * 5) (primorial 5) = 0 := by
    rw [gapCountK_eq_of_eq hprim5, gapCountK_def, kappa_def,
      consecCore_eq_fwdConsecCore_unitSet_of_jacobsthal
        (isConfiguration_iff.mpr (Finset.mem_insert_self _ _))
        ((configLen_pair_zero (by decide : 2 * 5 < 30)).symm ▸ hL),
      ← fwdKappa_def, ← arithGapCount_eq_fwdKappa (by decide : 2 * 5 < 30),
      arithGapCount_def, unitSet_thirty]
    decide
  have hsum :
      (∑ k ∈ Finset.Icc 2 (5 + 1),
        primorialGapCoeff 5 (k - 2) (primorial 7)
          ({0, ((2 * 5 : ℕ) : ZMod (primorial 7))} : Finset (ZMod (primorial 7)))) = 0 := by
    rw [sum_primorialGapCoeff_eq_gapCountK le_rfl hp7 (by decide) le_rfl fun _ _ hr ↦ hr,
      hgap, Nat.cast_zero]
  exact ⟨le_rfl, hp7, by decide, hp5, le_rfl, fun _ _ hr ↦ hr, hsum, hgap⟩

/-- Disproof of the unconditioned statement of `prop:sum_coeffs`: the coefficient sum need not
equal `gapCountK (2 * a) (q#)` when `a < 5` (e.g., at `p = 3, a = 2, q = 2`). -/
theorem prop_sum_coeffs_unconditional_false :
    ¬ ∀ (p a q : ℕ), p.Prime → 0 < a → a < p → q.Prime → q ≤ a →
      (∀ r, r.Prime → r ≤ a → r ≤ q) →
      ∑ k ∈ Finset.Icc 2 (a + 1),
        primorialGapCoeff a (k - 2) (primorial p)
          ({0, ((2 * a : ℕ) : ZMod (primorial p))} : Finset (ZMod (primorial p))) =
        (gapCountK (2 * a) (primorial q) : ℤ) := by
  intro h
  rcases prop_sum_coeffs_counterexamples with ⟨⟨hq, hmax, ⟨hp, hap⟩, hsum, _, hne⟩, _⟩
  exact hne ((hsum 3 hp hap).symm.trans (h 3 2 2 hp (by decide) hap hq le_rfl hmax))

/-! ### Section 4.2 remark (`p = 43`, OEIS A048670): gap of length `90` in `U(43#)` -/

/-- Exact value of the primorial `43#`. -/
theorem primorial_forty_three : primorial 43 = 13082761331670030 := by
  rw [primorial_eq_prod_primesLE]
  decide

private theorem coprime_witness_primorial_43 :
    Nat.Coprime 5646521354328797 (primorial 43) := by
  rw [primorial_forty_three]
  decide

private theorem coprime_witness_add_ninety_primorial_43 :
    Nat.Coprime (5646521354328797 + 90) (primorial 43) := by
  rw [primorial_forty_three]
  decide

private theorem not_coprime_witness_Ioo_primorial_43 :
    ∀ d ∈ Finset.Ioo 0 90, ¬ Nat.Coprime (5646521354328797 + d) (primorial 43) := by
  rw [primorial_forty_three]
  decide

/-- Lower bound `90 ≤ Nat.jacobsthal (primorial 43)` witnessed by the length-`90` gap starting at
`5646521354328797` (OEIS A048670, Section 4.2 remark). -/
theorem jacobsthal_primorial_43_ge_90 : 90 ≤ Nat.jacobsthal (primorial 43) := by
  by_contra! hlt
  obtain ⟨i, hi, hcop⟩ :=
    (Nat.jacobsthal_le_iff_forall_nat (primorial_pos 43)).mp
      (by omega : Nat.jacobsthal (primorial 43) ≤ 89) (5646521354328797 + 1)
  exact not_coprime_witness_Ioo_primorial_43 (i + 1)
    (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) (by rwa [add_assoc, add_comm 1 i] at hcop)

/-- Existence of a gap of length `90` in `U(43#)` (`arithGapCount 90 (primorial 43) > 0`). -/
theorem arithGapCount_90_primorial_43_pos : 0 < arithGapCount 90 (primorial 43) := by
  rw [arithGapCount_def]
  refine Finset.card_pos.mpr ⟨((5646521354328797 : ℕ) : ZMod (primorial 43)),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      mem_unitSet_iff.mpr ((ZMod.isUnit_iff_coprime _ _).mpr coprime_witness_primorial_43), ?_,
      fun d hd ↦ ?_⟩⟩
  · rw [← Nat.cast_add, mem_unitSet_iff, ZMod.isUnit_iff_coprime]
    exact coprime_witness_add_ninety_primorial_43
  · rw [← Nat.cast_add, mem_unitSet_iff, ZMod.isUnit_iff_coprime]
    exact not_coprime_witness_Ioo_primorial_43 d hd

/-- Section 4.2 remark (`p = 43`, `D = 90 = 2 * 45`): for every prime `p > 45`, the coefficient sum
`S` for `a = 45` is nonzero, since `arithGapCount 90 (primorial 43) > 0`. -/
theorem sum_primorialGapCoeff_45_ne_zero {p : ℕ} (hp : p.Prime) (hp45 : 45 < p) :
    ∑ k ∈ Finset.Icc 2 (45 + 1),
      primorialGapCoeff 45 (k - 2) (primorial p)
        ({0, ((2 * 45 : ℕ) : ZMod (primorial p))} : Finset (ZMod (primorial p))) ≠ 0 := by
  have hmax : ∀ r, r.Prime → r ≤ 45 → r ≤ 43 := fun r hr hr45 ↦ by
    by_contra hgt
    rcases show r = 44 ∨ r = 45 by omega with rfl | rfl <;> exact absurd hr (by decide)
  rw [sum_primorialGapCoeff_eq_arithGapCount
    (filter_prime_Iic_subset_primeFactors_primorial (le_of_lt hp45)) (by decide)
    (two_mul_lt_primorial_of_prime_lt hp (by decide) hp45) (by decide) hmax]
  exact Int.ofNat_ne_zero.mpr arithGapCount_90_primorial_43_pos.ne'

end

end Papers.arxiv_2311_06873
